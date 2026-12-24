import OMAReductions.R_oeis_a092937_R1
import Mathlib

/-
# Divergence of the modal surrounding gap in A092937

-- Credit: @William7743
-- Agent: Codex

H2 of @green1052's reduction, Lean statement by @retiredrats.

An odd prime interval of length d contributes d/2 even samples, each
of weight 1/d. The total weight therefore controls the number of
primes up to half the cutoff. Splitting at K bounds the contribution
of small gaps by the peak frequency times a harmonic sum. The other
samples have weight at most 1/K. This use of the sampling measure is
specific to surrounding gaps.

Take X = 10^n, j = floor(log base 16 of X), t = floor(log base 256 of j).
The two-residue upper sieve, uniform for 1 <= d <= 2^t, bounds the
number of prime pairs p,p+d with p < X by 5X/2^(10t) for large t.
At K = 2^(9t), no such d can give a peak, by Chebyshev's lower bound.
The conclusion applies to every maximizer even before breaking ties.
It does not address the question about multiples of six.

The finite sieve and its logarithmic windows adapt our previous A379652,
A369463 and A069180 arguments. The needed estimates are proved here.
-/

namespace GapGrowth
open Finset Filter
open scoped Topology

/-- The points in one residue class that have avoided the sieving
classes for every modulus in P. -/
def siftSet (N : ℕ) (R : ℕ → Finset ℕ) (P : Finset ℕ) (m a : ℕ) : Finset ℕ :=
  (range N).filter fun x => x % m = a % m ∧ ∀ p ∈ P, x % p ∉ R p

lemma one_class (N m a : ℕ) (pm : 0 < m) (R : ℕ → Finset ℕ) :
    |((siftSet N R ∅ m a).card:ℝ) - (N:ℝ)/m| ≤ 1 := by
  let A := siftSet N R ∅ m a
  have low : (range (N/m)).card ≤ A.card := by
    apply card_le_card_of_injOn (fun i => a%m + m*i)
    · intro i hi
      have b := Nat.mul_le_mul_left m (show i+1 ≤ N/m from mem_range.mp hi)
      have b' := b.trans (Nat.mul_div_le _ _)
      have sa := Nat.mod_lt a pm
      rw [mul_add,mul_one] at b'
      exact mem_filter.mpr ⟨mem_range.mpr (show a%m+m*i < N by omega),by simp⟩
    · intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left pm (Nat.add_left_cancel eq)
  have high : A.card ≤ (range (N/m+1)).card := by
    apply card_le_card_of_injOn (fun x => x/m)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hx).1).le))
    · intro x hx y hy eq
      change x/m=y/m at eq
      have r : x%m=y%m := (mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm
      calc
        x = x%m + m*(x/m) := (Nat.mod_add_div x m).symm
        _ = y%m + m*(y/m) := by rw [eq,r]
        _ = y := Nat.mod_add_div _ _
  rw [card_range] at low high
  have mx : (0:ℝ) < m := by positivity
  have l : ((N/m:ℕ):ℝ) ≤ (A.card:ℝ) := by exact_mod_cast low
  have h : (A.card:ℝ) ≤ ((N/m:ℕ):ℝ) + 1 := by exact_mod_cast high
  have al : ((N/m:ℕ):ℝ) ≤ (N:ℝ)/m :=
    (le_div_iff₀ mx).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
  have ah : (N:ℝ)/m < ((N/m:ℕ):ℝ) + 1 :=
    (div_lt_iff₀ mx).mpr (by
      rw [mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ N pm)
  change |(A.card:ℝ) - (N:ℝ)/m| ≤ 1
  rw [abs_le]
  constructor <;> linarith

lemma split_class (N : ℕ) (R : ℕ → Finset ℕ) (P : Finset ℕ)
    {m p : ℕ} (co : m.Coprime p) (a : ℕ) (lim : ∀ r ∈ R p, r < p) :
    let lift := fun r => (Nat.chineseRemainder co a r).val
    (siftSet N R (insert p P) m a).card +
      (∑ r ∈ R p, (siftSet N R P (m*p) (lift r)).card) =
      (siftSet N R P m a).card := by
  intro lift
  let A := siftSet N R P m a
  have split (r) (hr : r ∈ R p) :
      siftSet N R P (m*p) (lift r) = A.filter fun x => x%p=r := by
    ext x
    have hrm : lift r ≡ a [MOD m] := (Nat.chineseRemainder co a r).property.1
    have hrp : lift r ≡ r [MOD p] := (Nat.chineseRemainder co a r).property.2
    have eq : x%(m*p) = (lift r)%(m*p) ↔ x%m=a%m ∧ x%p=r := by
      change x ≡ lift r [MOD m*p] ↔ _
      rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
      change x%m=lift r%m ∧ x%p=lift r%p ↔ _
      rw [show lift r%m=a%m from hrm,show lift r%p=r%p from hrp,Nat.mod_eq_of_lt (lim r hr)]
    simp only [A,siftSet,mem_filter,eq]
    tauto
  have keep : siftSet N R (insert p P) m a = A.filter fun x => x%p ∉ R p := by
    ext x
    simp only [A,siftSet,mem_filter,forall_mem_insert]
    tauto
  rw [keep,sum_congr rfl (fun r hr => congrArg Finset.card (split r hr)),
      sum_card_fiberwise_eq_card_filter A (R p) (fun x => x%p),add_comm]
  exact card_filter_add_card_filter_not (s:=A) (fun x => x%p ∈ R p)

noncomputable def predicted (N m h : ℕ) (P : Finset ℕ) : ℝ :=
  (N:ℝ)/m * ∏ r ∈ P,(1-(h:ℝ)/r)

/-- Error allowance in the inclusion-exclusion recursion. The first term
decreases with depth, the second pays for rounding residue-class counts. -/
noncomputable def allowance (N m h : ℕ) (P : Finset ℕ) (l : ℕ) : ℝ :=
  (N:ℝ)/m * ((2:ℝ)⁻¹)^l * (∏ r ∈ P,(1+2*(h:ℝ)/r)) +
    (1+(P.card:ℝ)*h)^l

lemma at_depth_zero (N m a h : ℕ) (R : ℕ → Finset ℕ) {P : Finset ℕ}
    (pm : 0 < m) (big : ∀ r ∈ P,h < r) :
    |((siftSet N R P m a).card:ℝ)-predicted N m h P| ≤ allowance N m h P 0 := by
  have sub : siftSet N R P m a ⊆ siftSet N R ∅ m a := by
    intro n hn
    obtain ⟨mem,eq,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem,eq,by simp⟩
  have low (r) (hr : r ∈ P) : (0:ℝ) ≤ 1-(h:ℝ)/r :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (big r hr).le) (by positivity))
  have e : ∏ r ∈ P,(1-(h:ℝ)/r) ≤ 1 :=
    prod_le_one low (fun r _ => sub_le_self _ (by positivity))
  have g : (1:ℝ) ≤ ∏ r ∈ P,(1+2*(h:ℝ)/r) :=
    one_le_prod (fun r _ => le_add_of_nonneg_right (by positivity))
  have p0 : 0 ≤ predicted N m h P := mul_nonneg (by positivity) (prod_nonneg low)
  have p1 : predicted N m h P ≤ (N:ℝ)/m :=
    mul_le_of_le_one_right (by positivity) e
  have lower : (N:ℝ)/m+1 ≤ allowance N m h P 0 := by
    simp only [allowance,pow_zero,mul_one]
    exact add_le_add_left (le_mul_of_one_le_right (by positivity) g) _
  have cnt : ((siftSet N R P m a).card:ℝ) ≤ (siftSet N R ∅ m a).card := by
    exact_mod_cast card_le_card sub
  have cover := (abs_le.mp (one_class N m a pm R)).2
  have none : (0:ℝ) ≤ (siftSet N R P m a).card := by positivity
  rw [abs_le]
  constructor <;> linarith only [none,lower,cover,cnt,p0,p1]

lemma predicted_insert (N m h : ℕ) {p : ℕ} {P : Finset ℕ} (fresh : p ∉ P) :
    predicted N m h (insert p P) =
      predicted N m h P - (h:ℝ) * predicted N (m*p) h P := by
  simp only [predicted,prod_insert fresh,Nat.cast_mul,div_eq_mul_inv,mul_inv]
  ring

lemma allowance_insert (N m h l : ℕ) {p : ℕ} {P : Finset ℕ} (fresh : p ∉ P) :
    allowance N m h P (l+1) + (h:ℝ)*allowance N (m*p) h P l ≤
      allowance N m h (insert p P) (l+1) := by
  let x := 1+(P.card:ℝ)*h
  have poly : x^(l+1)+(h:ℝ)*x^l ≤ (1+((P.card:ℝ)+1)*h)^(l+1) := by
    rw [show 1+((P.card:ℝ)+1)*h=x+h by unfold x;ring,
        pow_succ',pow_succ' (x+h),← add_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold x;positivity)
      (le_add_of_nonneg_right (by positivity)) _) (by unfold x;positivity)
  unfold x at poly
  simp only [allowance,prod_insert fresh,card_insert_of_notMem fresh,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,pow_succ,div_eq_mul_inv,mul_inv]
  rw [pow_succ,pow_succ] at poly
  linarith only [poly]

lemma combine_errors (R : Finset ℕ) (x f M T A B : ℝ) (w : ℕ → ℝ)
    (eq : x+∑ r ∈ R,w r = f)
    (base : |f-M| ≤ A) (pieces : ∀ r ∈ R, |w r - T| ≤ B) :
    |x-(M-(R.card:ℝ)*T)| ≤ A+(R.card:ℝ)*B := by
  have err : |∑ r ∈ R,(w r-T)| ≤ (R.card:ℝ)*B :=
    (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum pieces).trans_eq (by simp))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at err
  have same : x-(M-(R.card:ℝ)*T) = (f-M)-((∑ r ∈ R,w r)-(R.card:ℝ)*T) := by
    linarith only [eq]
  rw [same]
  exact (abs_sub _ _).trans (add_le_add base err)

set_option maxHeartbeats 1200000 in
lemma elementary_sieve (N h : ℕ) (R : ℕ → Finset ℕ)
    (P : Finset ℕ) (valid : ∀ r ∈ P, r.Prime ∧ h < r ∧
      (R r).card=h ∧ ∀ v ∈ R r, v < r)
    (m a l : ℕ) (pm : 0 < m) (co : ∀ r ∈ P, m.Coprime r) :
    |((siftSet N R P m a).card:ℝ)-predicted N m h P| ≤ allowance N m h P l := by
  induction P using Finset.induction_on generalizing m a l with
  | empty =>
    simp only [predicted,allowance,prod_empty,mul_one,card_empty,Nat.cast_zero,
      zero_mul,add_zero,one_pow]
    exact (one_class N m a pm R).trans (le_add_of_nonneg_left (by positivity))
  | @insert r P fresh ih =>
    obtain ⟨prime,_,hr,lim⟩ := valid r (mem_insert_self _ _)
    cases l with
    | zero => exact at_depth_zero N m a h R pm (fun s hs => (valid s hs).2.1)
    | succ l =>
      have rest := fun s (hs : s ∈ P) => valid s (mem_insert_of_mem hs)
      have cop := co r (mem_insert_self _ _)
      let lift := fun v => (Nat.chineseRemainder cop a v).val
      let w (v : ℕ) : ℝ := (siftSet N R P (m*r) (lift v)).card
      have total : ((siftSet N R (insert r P) m a).card:ℝ) +
          (∑ v ∈ R r,w v) = (siftSet N R P m a).card := by
        unfold w lift
        exact_mod_cast split_class N R P cop a lim
      have main := ih rest m a (l+1) pm (fun s hs => co s (mem_insert_of_mem hs))
      have side (v) (_hv : v ∈ R r) :
          |w v-predicted N (m*r) h P| ≤ allowance N (m*r) h P l := by
        apply ih rest _ _ _ (Nat.mul_pos pm prime.pos)
        intro s hs
        have distinct : r ≠ s := by intro e;exact fresh (e.symm ▸ hs)
        exact (co s (mem_insert_of_mem hs)).mul_left
          ((Nat.coprime_primes prime (rest s hs).1).mpr distinct)
      have estimate := combine_errors (R r) _ _ _ _ _ _ w total main side
      rw [hr] at estimate
      rw [predicted_insert _ _ _ fresh]
      exact estimate.trans (allowance_insert N m h l fresh)

noncomputable def euler (P : Finset ℕ) : ℝ := ∏ r ∈ P,(1-(r:ℝ)⁻¹)⁻¹

lemma scale_lower (m : ℕ) :
    (m:ℝ)/2 ≤ euler (2^m+1).primesBelow := by
  let Z := (2:ℕ)^m
  let f : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)⁻¹
    map_one' := by simp
    map_mul' := by intro a b; simp [mul_comm] }
  have small {q : ℕ} (hq : q.Prime) : ‖f q‖ < 1 := by
    have hi : (1:ℝ) < q := by exact_mod_cast hq.one_lt
    change ‖(q:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hi
  have sum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=f) small (Z+1)).2
  have sums : HasSum ((Z+1).smoothNumbers.indicator (fun n : ℕ => (n:ℝ)⁻¹))
      (euler (Z+1).primesBelow) := hasSum_subtype_iff_indicator.mp sum
  have bound : (harmonic Z:ℝ) ≤ euler (Z+1).primesBelow := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [← sums.tsum_eq]
    have nn (n : ℕ) : 0 ≤ (Z+1).smoothNumbers.indicator (fun i : ℕ => (i:ℝ)⁻¹) n :=
      Set.indicator_apply_nonneg (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    calc
      _ = ∑ n ∈ Icc 1 Z,(Z+1).smoothNumbers.indicator (fun i : ℕ => (i:ℝ)⁻¹) n := by
        refine sum_congr rfl (fun n hn => ?_)
        have p := mem_Icc.mp hn
        rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt p.1 (by omega))]
      _ ≤ _ := sums.summable.sum_le_tsum _ (fun n _ => nn n)
  refine le_trans ?_ bound
  have pm : 0 < (Z:ℝ) := by unfold Z;positivity
  have h := (Real.log_le_log pm (show (Z:ℝ) ≤ ((Z+1:ℕ):ℝ) by simp)).trans
    (log_add_one_le_harmonic Z)
  unfold Z at h ⊢
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
  have g : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have g' : (m:ℝ)/2 ≤ (m:ℝ)*Real.log 2 := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) m)
  exact g'.trans h

lemma zeta_bound :
    ∃ m₀ : ℕ, ∀ m : ℕ,m₀ ≤ m →
    (∑' n : ℕ,1/(n:ℝ)^(1+1/(m:ℝ))) ≤ 2*m := by
  have tend : Tendsto (fun m : ℕ => (1:ℝ)+1/(m:ℝ)) atTop (𝓝[>] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have t : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_natCast_atTop_atTop.inv_tendsto_atTop
      simpa [one_div] using t.const_add (1:ℝ)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      exact show (1:ℝ) < 1+1/(m:ℝ) from lt_add_of_pos_right _ (by positivity)
  have close := tendsto_sub_mul_tsum_nat_rpow.comp tend
  obtain ⟨K,hK⟩ := eventually_atTop.1 (close.eventually (gt_mem_nhds
    (by norm_num : (1:ℝ)<2)))
  refine ⟨K+1,?_⟩
  intro m late
  have pos : 0 < m := by omega
  have u : (1+1/(m:ℝ)-1)*(∑' n : ℕ,1/(n:ℝ)^(1+1/(m:ℝ))) < 2 := hK m (by omega)
  rw [add_sub_cancel_left,one_div,inv_mul_eq_div] at u
  simpa only [one_div] using ((div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp u).le

lemma euler_factor {x : ℝ} (hx : 2 ≤ x) : 1 ≤ (1-x⁻¹)⁻¹ ∧
    0 < 1-x⁻¹ ∧ (1-x⁻¹)⁻¹ ≤ 1+2/x := by
  have h : 0 < x := by linarith
  have p : 0 < 1-x⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  refine ⟨(one_le_inv₀ p).mpr (by simp [inv_nonneg.mpr h.le]),p,?_⟩
  rw [inv_le_iff_one_le_mul₀ p]
  field_simp
  nlinarith

lemma euler_scaled {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (bound : p ≤ 2^m) :
    let s := 1+1/(m:ℝ)
    let z := 1/(p:ℝ)^s
    0 < 1-z ∧ (1-(p:ℝ)⁻¹)⁻¹ ≤ ((1-z)⁻¹)^4 := by
  intro s z
  have hx : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (0:ℝ) < p := by linarith
  have mp : (0:ℝ) < m := by positivity
  have hsm : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  have sm : (p:ℝ) ≤ (p:ℝ)^s := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤p) hsm)
  have pos : 0 < z := by unfold z;positivity
  have sub : 0 < 1-z := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  refine ⟨sub,?_⟩
  have cap : (p:ℝ)^(1/(m:ℝ)) ≤ 2 := by
    have r : (2^m:ℝ)^(1/(m:ℝ))=2 := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
          mul_one_div_cancel mp.ne',Real.rpow_one]
    exact (Real.rpow_le_rpow h.le (by exact_mod_cast bound) (by positivity)).trans_eq r
  have power : (p:ℝ)^s ≤ p*2 := by
    unfold s
    rw [Real.rpow_add h,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left cap h.le
  have lower : 2/(p:ℝ) ≤ 4*z := by
    unfold z
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ h (by positivity)).mpr
    linarith
  have inv : 1+z ≤ (1-z)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ sub).mpr
    nlinarith [sq_nonneg z]
  calc
    _ ≤ 1+2/(p:ℝ) := (euler_factor hx).2.2
    _ ≤ 1+4*z := by linarith only [lower]
    _ ≤ (1+z)^4 := by
      have a : 0 ≤ z^3 := by positivity
      nlinarith [sq_nonneg z, show 0 ≤ z^4 by positivity]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) inv _

lemma euler_upper :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → euler (2^m+1).primesBelow ≤ (2*(m:ℝ))^4 := by
  obtain ⟨M,ub⟩ := zeta_bound
  refine ⟨M+1,?_⟩
  intro m late
  have hm : 0 < m := by omega
  let s := 1+1/(m:ℝ)
  have hs : 1 < s := lt_add_of_pos_right _ (by positivity)
  let f : ℕ →* ℝ := {
    toFun := fun n => 1/(n:ℝ)^s
    map_one' := by simp
    map_mul' := by
      intro a b
      simp only [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),one_div,mul_inv] }
  have sum : Summable f := Real.summable_one_div_nat_rpow.mpr hs
  let P := (2^m+1).primesBelow
  have ef (p : ℕ) (hp : p ∈ P) : (1-(p:ℝ)⁻¹)⁻¹ ≤ ((1-f p)⁻¹)^4 := by
    obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp hp
    exact (euler_scaled hm pr (by omega)).2
  have h : euler P ≤ ∏ p ∈ P, ((1-f p)⁻¹)^4 := by
    apply prod_le_prod _ ef
    intro p hp
    exact zero_le_one.trans (euler_factor
      (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le : (2:ℝ) ≤ p)).1
  rw [prod_pow,EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers sum] at h
  have nn (i : ℕ) : 0 ≤ f i := by change 0 ≤ 1/(i:ℝ)^s; positivity
  exact h.trans (pow_le_pow_left₀ (tsum_nonneg (fun i => nn _))
    ((Summable.tsum_subtype_le f _ nn sum).trans (ub m (by omega))) 4)

lemma euler_pos {P : Finset ℕ} (good : ∀ p ∈ P,p.Prime) :
    1 ≤ euler P := one_le_prod (fun p h =>
      (euler_factor (show (2:ℝ) ≤ p by exact_mod_cast (good p h).two_le)).1)

lemma euler_divide {P Q : Finset ℕ} (sub : Q ⊆ P) :
    euler (P \ Q)*euler Q=euler P := prod_sdiff sub

lemma small_reciprocals {P : Finset ℕ} (good : ∀ p ∈ P,p.Prime) :
    ∑ p ∈ P,(p:ℝ)⁻¹ ≤ Real.log (euler P) := by
  have pos (p : ℕ) (hp : p ∈ P) : 0 < (1-(p:ℝ)⁻¹) :=
    (euler_factor (by exact_mod_cast (good p hp).two_le : (2:ℝ) ≤ p)).2.1
  unfold euler
  rw [Real.log_prod (fun p hp => (inv_pos.mpr (pos p hp)).ne')]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  linarith only [Real.log_le_sub_one_of_pos (pos p hp)]

lemma harmonic_primes {b : ℕ}
    (cap : euler (2^b+1).primesBelow ≤ (2*(b:ℝ))^4) :
    ∑ p ∈ (2^b+1).primesBelow,((p:ℕ):ℝ)⁻¹ ≤ 4*Real.log (2*b) := by
  have primes : ∀ p ∈ (2^b+1).primesBelow,p.Prime :=
    fun _ hp => (Nat.mem_primesBelow.mp hp).2
  have t := Real.log_le_log (zero_lt_one.trans_le (euler_pos primes)) cap
  rw [Real.log_pow,Nat.cast_ofNat] at t
  exact (small_reciprocals primes).trans t

lemma one_sub_sum {P : Finset ℕ} (w : ℕ → ℝ)
    (good : ∀ p ∈ P,0 ≤ w p ∧ w p ≤ 1) :
    1-∑ p ∈ P,w p ≤ ∏ p ∈ P,(1-w p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P notin ih =>
    have all (q) (hq : q ∈ P) := good q (mem_insert_of_mem hq)
    obtain ⟨low,high⟩ := good p (mem_insert_self _ _)
    rw [sum_insert notin,prod_insert notin]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih all) (sub_nonneg.mpr high))
    have pos := mul_nonneg low (sum_nonneg (s:=P) (fun q hq => (all q hq).1))
    linarith only [pos]

lemma limited_bad {b w D : ℕ} (small : D ≤ 2^(4*b)) (pos : 0 < D)
    (scale : 8*b ≤ 2^w) (P : Finset ℕ)
    (valid : ∀ p ∈ P, p.Prime ∧ 2^w < p ∧ p ∣ D) : euler P ≤ 2 := by
  have size : P.card ≤ 4*b := by
    have pd := prod_primes_dvd D (fun p h => (valid p h).1.prime)
      (fun p h => (valid p h).2.2)
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← prod_const]
    exact (prod_le_prod' (s:=P) (fun p h => (valid p h).1.two_le)).trans
      ((Nat.le_of_dvd pos pd).trans small)
  have m : 2*(P.card:ℝ) ≤ 2^w := by exact_mod_cast (by omega : 2*P.card ≤ 2^w)
  have bound : ∑ p ∈ P,(p:ℝ)⁻¹ ≤ 1/2 := by
    calc
      _ ≤ ∑ _p ∈ P, ((2:ℝ)^w)⁻¹ := by
        apply sum_le_sum
        intro p h
        exact (inv_anti₀ (by positivity) (by exact_mod_cast (valid p h).2.1.le))
      _ = (P.card:ℝ) / 2^w := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
        linarith only [m]
  have low : (1:ℝ)/2 ≤ ∏ p ∈ P,(1-(p:ℝ)⁻¹) := by
    refine le_trans (show (1:ℝ)/2 ≤ 1-∑ p ∈ P,(p:ℝ)⁻¹ by linarith only [bound]) ?_
    apply one_sub_sum
    intro p hp
    have two : (2:ℝ) ≤ p := by exact_mod_cast (valid p hp).1.two_le
    exact ⟨by positivity,(inv_lt_one_of_one_lt₀ (by linarith : (1:ℝ)<p)).le⟩
  unfold euler
  rw [prod_inv_distrib]
  exact (inv_anti₀ (by norm_num : (0:ℝ)<1/2) low).trans_eq (by norm_num)

lemma product_squeeze {P : Finset ℕ} (large : ∀ r ∈ P, 2 < r) :
    (∏ r ∈ P,(1-(2:ℝ)/r))*(euler P)^2 ≤ 1 ∧
    (∏ r ∈ P,(1+(4:ℝ)/r)) ≤ (euler P)^4 := by
  have pos (r : ℕ) (hr : r ∈ P) : (2:ℝ) < r := by exact_mod_cast large r hr
  constructor
  · unfold euler
    rw [← prod_pow,← prod_mul_distrib]
    apply prod_le_one
    · intro r hr
      have h := pos r hr
      apply mul_nonneg _ (sq_nonneg _)
      exact sub_nonneg.mpr (div_le_one_of_le₀ h.le (by linarith))
    intro r hr
    have two := pos r hr
    have hi := (euler_factor two.le).2.1
    rw [inv_pow,← div_eq_mul_inv]
    apply (div_le_one (pow_pos hi _)).mpr
    rw [div_eq_mul_inv]
    nlinarith only [sq_nonneg ((r:ℝ)⁻¹)]
  · unfold euler
    rw [← prod_pow]
    apply prod_le_prod (fun r _ => by positivity)
    intro r hr
    have hx := pos r hr
    have hi := (euler_factor hx.le).2.1
    have pv : 0 ≤ (r:ℝ)⁻¹ := by positivity
    have inv : 1+(r:ℝ)⁻¹ ≤ (1-(r:ℝ)⁻¹)⁻¹ := by
      rw [← one_div (1-(r:ℝ)⁻¹)]
      apply (le_div_iff₀ hi).mpr
      nlinarith only [sq_nonneg ((r:ℝ)⁻¹)]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) inv 4)
    rw [div_eq_mul_inv]
    linarith only [sq_nonneg ((r:ℝ)⁻¹),pow_nonneg pv 3,pow_nonneg pv 4]

lemma relative_size {S P : Finset ℕ} (pr : ∀ r ∈ P,r.Prime) (sub : S ⊆ P) :
    euler S ≤ euler P := by
  calc
    _ ≤ euler (P \ S)*euler S := by
      apply le_mul_of_one_le_left
      · exact zero_le_one.trans (euler_pos (fun r hr => pr r (sub hr)))
      · exact euler_pos (fun r hr => pr r (mem_sdiff.mp hr).1)
    _ = _ := euler_divide sub

lemma enough_weight {R A U M : ℝ} (m0 : 0 ≤ M) (a0 : 0 < A)
    (base : M/2 ≤ R*2*A) (budget : U*(4*A)^2 ≤ M^2) :
    U ≤ R^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < (4*A)^2 by positivity)
  apply budget.trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ m0 (by linarith only [base]) _

set_option maxHeartbeats 1000000 in
lemma select_moduli {M w b U D : ℕ}
    (small : D ≤ 2^(4*b)) (pos : 0 < D) (scale : 8*b ≤ 2^w)
    (large : 2 ≤ 2^w) (wm : w ≤ M) (pw : 0 < w)
    (upper : euler (2^w+1).primesBelow ≤ (2*(w:ℝ))^4)
    (all : euler (2^M+1).primesBelow ≤ (2*(M:ℝ))^4)
    (budget : U*(4*(2*w)^4)^2 ≤ M^2) :
    ∃ P : Finset ℕ, (∀ r ∈ P, r.Prime ∧ 2^w < r ∧ r ≤ 2^M ∧ ¬ r ∣ D) ∧
      P.card ≤ 2^M ∧
      (U:ℝ)*(∏ r ∈ P,(1-(2:ℝ)/r)) ≤ 1 ∧
      (∏ r ∈ P,(1+(4:ℝ)/r)) ≤ (2*(M:ℝ))^16 := by
  let A := (2^M+1).primesBelow
  let S := (2^w+1).primesBelow
  let B := A \ S
  let J := B.filter (fun r => r ∣ D)
  let P := B \ J
  have prime (p : ℕ) (hp : p ∈ A) := (Nat.mem_primesBelow.mp hp).2
  have sub : S ⊆ A := by
    intro r hr
    obtain ⟨g,t⟩ := Nat.mem_primesBelow.mp hr
    exact Nat.mem_primesBelow.mpr
      ⟨g.trans_le (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) wm) 1),t⟩
  have high (r : ℕ) (hr : r ∈ B) : 2^w < r := by
    obtain ⟨inA,out⟩ := Finset.mem_sdiff.mp hr
    by_contra! low
    exact out (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le low,prime r inA⟩)
  have saved : euler J ≤ 2 := by
    apply limited_bad small pos scale
    intro r hr
    obtain ⟨inB,hit⟩ := mem_filter.mp hr
    exact ⟨prime r (Finset.mem_sdiff.mp inB).1,high r inB,hit⟩
  have valid (r) (hr : r ∈ P) :
      r.Prime ∧ 2^w < r ∧ r ≤ 2^M ∧ ¬ r ∣ D := by
    obtain ⟨inB,out⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨up,pr⟩ := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp inB).1
    exact ⟨pr,high r inB,Nat.le_of_lt_succ up,fun yes => out (mem_filter.mpr ⟨inB,yes⟩)⟩
  have p1 := euler_pos (P:=P) (fun r hr => (valid r hr).1)
  have s1 := euler_pos (P:=S) (fun r hr => prime r (sub hr))
  have lower : (M:ℝ)/2 ≤ euler P*2*(2*(w:ℝ))^4 := by
    calc
      _ ≤ euler A := scale_lower _
      _ = euler P*euler J*euler S := by
        rw [show euler P * euler J=euler B from euler_divide (filter_subset _ _),euler_divide sub]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left saved (zero_le_one.trans p1))
        upper (zero_le_one.trans s1) (by positivity)
  have charge : (U:ℝ) ≤ euler P^2 :=
    enough_weight (by positivity) (by positivity) lower (by exact_mod_cast budget)
  obtain ⟨main,err⟩ := product_squeeze (P:=P) (fun r hr => large.trans_lt (valid r hr).2.1)
  have cap : P.card ≤ 2^M := by
    have g : P ⊆ Icc 1 (2^M) := fun r hr => mem_Icc.mpr
        ⟨(valid r hr).1.pos,(valid r hr).2.2.1⟩
    simpa [Nat.card_Icc] using card_le_card g
  refine ⟨P,valid,cap,?_,?_⟩
  · rw [mul_comm]
    have density : 0 ≤ ∏ r ∈ P,(1-(2:ℝ)/r) := by
      apply prod_nonneg
      intro r hr
      exact sub_nonneg.mpr (div_le_one_of_le₀
        (by exact_mod_cast (large.trans (valid r hr).2.1.le)) (by positivity))
    exact (mul_le_mul_of_nonneg_left charge density).trans main
  · have subset : P ⊆ A := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
    refine err.trans ((pow_le_pow_left₀ (zero_le_one.trans p1)
      ((relative_size prime subset).trans all) 4).trans_eq ?_)
    rw [← pow_mul]

lemma eventually_eighth :
    ∃ N : ℕ, ∀ t : ℕ,N ≤ t → t^8 ≤ 2^t := by
  have f := tendsto_pow_const_div_const_pow_of_one_lt 8 (show (1:ℝ)<2 by norm_num)
  obtain ⟨N,h⟩ := eventually_atTop.1 (f.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨N,?_⟩
  intro t ht
  have small : (t:ℝ)^8/2^t<1 := h t ht
  exact_mod_cast ((div_lt_one (by positivity)).mp small).le

lemma scale_budget (t : ℕ) (large : 128 ≤ t) (eighth : t^8 ≤ 2^t) :
    let b := 2^(8*t)
    let w := 16*t
    let M := 2^(6*t)
    let U := 2^(10*t)
    let L := 2^t
    w ≤ M ∧ 8*b ≤ 2^w ∧ U*(4*(2*w)^4)^2 ≤ M^2 ∧
    U*(2*M)^16 ≤ 2^L ∧ U*(1+2^M*2)^L ≤ 2^(2^(8*t-2)) := by
  intro b w M U L
  have sq : t^2 ≤ 2^t :=
    (Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 2 ≤ 8)).trans eighth
  have tM : 2^t ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
  have Mbig : 2 ≤ M := le_trans (Nat.le_self_pow (by omega : t ≠ 0) _) tM
  have fee : 10*t + (1+6*t)*16 ≤ L := by
    unfold L
    nlinarith
  have tiny : (M+2)*L + 10*t ≤ 2^(8*t-2) := by
    have lo : 10*t ≤ L := by omega
    calc
      _ ≤ (M+2)*L + L := Nat.add_le_add_left lo _
      _ = (M+3)*L := by ring
      _ ≤ (4*M)*L := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(2+6*t+t) := by unfold M L; rw [pow_add,pow_add];rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold w
    nlinarith only [large,sq,tM]
  · change 2^3*2^(8*t) ≤ 2^(16*t)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have volume : U*(4*(2*w)^4)^2 = 2^(10*t+44)*t^8 := by
      unfold U w
      rw [pow_add];ring
    calc
      _ = 2^(10*t+44)*t^8 := volume
      _ ≤ 2^(10*t+44)*2^t := Nat.mul_le_mul_left _ eighth
      _ = 2^(10*t+44+t) := by rw [← pow_add]
      _ ≤ M^2 := by
        unfold M
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · change 2^(10*t)*(2^1*2^(6*t))^16 ≤ 2^L
    rw [← pow_add,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) fee
  · have hi : 1+2^M*2 ≤ 2^(M+2) := by
      rw [pow_add]
      have pos : 0 < 2^M := by positivity
      omega
    calc
      _ ≤ U*(2^(M+2))^L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
      _ = 2^((M+2)*L+10*t) := by unfold U; rw [mul_comm,← pow_mul,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) tiny

lemma arithmetic_cost {U X M A E F W : ℝ} {l : ℕ}
    (u0 : 0 ≤ U) (x0 : 0 ≤ X)
    (start : F ≤ X*M+(X*((2:ℝ)⁻¹)^l*A+E))
    (main : U*M ≤ 1) (tail : U*A ≤ 2^l) (rounding : U*E ≤ W) :
    U*F ≤ 2*X+W := by
  have cost : U*A*((2:ℝ)⁻¹)^l ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr tail
  linarith only [rounding,mul_le_mul_of_nonneg_left start u0,
                  mul_le_mul_of_nonneg_left main x0,mul_le_mul_of_nonneg_left cost x0]

set_option maxHeartbeats 1600000 in
lemma count_residues {D N M w b L U W : ℕ}
    (init : 2 ≤ 2^w) (wm : w ≤ M) (pw : 0 < w)
    (small : D ≤ 2^(4*b)) (pos : 0 < D) (scale : 8*b ≤ 2^w)
    (upper : euler (2^w+1).primesBelow ≤ (2*(w:ℝ))^4)
    (all : euler (2^M+1).primesBelow ≤ (2*(M:ℝ))^4)
    (budget : U*(4*(2*w)^4)^2 ≤ M^2)
    (tail : U*(2*M)^16 ≤ 2^L)
    (rounding : U*(1+2^M*2)^L ≤ W)
    (F : Finset ℕ) (cap : ∀ x ∈ F,x < N)
    (avoid : ∀ r : ℕ,r.Prime → 2^w < r → r ≤ 2^M → ¬ r ∣ D →
      ∃ R : Finset ℕ, R.card=2 ∧ (∀ j ∈ R,j < r) ∧ ∀ x ∈ F,x%r ∉ R) :
    U*F.card ≤ 2*N+W := by
  classical
  obtain ⟨P,mods,size,first,other⟩ :=
    select_moduli small pos scale init wm pw upper all budget
  have get (r) (hr : r ∈ P) := avoid r (mods r hr).1
    (mods r hr).2.1 (mods r hr).2.2.1 (mods r hr).2.2.2
  choose! R classes using get
  have sub : F ⊆ siftSet N R P 1 0 := by
    intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (cap x hx),by simp [Nat.mod_one],
      fun r hr => (classes r hr).2.2 x hx⟩
  have est := elementary_sieve N 2 R P (fun r hr =>
    ⟨(mods r hr).1, init.trans_lt (mods r hr).2.1,(classes r hr).1,(classes r hr).2.1⟩)
    1 0 L (by decide) (fun _ _ => Nat.coprime_one_left _)
  have initial : (F.card:ℝ) ≤ predicted N 1 2 P+allowance N 1 2 P L := by
    have e : (F.card:ℝ) ≤ (siftSet N R P 1 0).card := by exact_mod_cast card_le_card sub
    linarith only [e,(abs_le.mp est).2]
  simp only [predicted,allowance,Nat.cast_one,Nat.cast_ofNat,div_one,
    show (2:ℝ)*2=4 by norm_num] at initial
  have tail' : (U:ℝ)*(∏ r ∈ P,(1+(4:ℝ)/r)) ≤ 2^L :=
    (mul_le_mul_of_nonneg_left other (by positivity : (0:ℝ) ≤ U)).trans
      (by exact_mod_cast tail)
  have round : U * (1+P.card*2)^L ≤ W :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_left (Nat.mul_le_mul_right 2 size) 1) L)).trans rounding
  have cm : (U:ℝ)*(1+(P.card:ℝ)*2)^L ≤ W := by exact_mod_cast round
  have total := arithmetic_cost (by positivity) (by positivity) initial first tail' cm
  exact_mod_cast total

lemma difference_cast {x y p : ℕ} (h : ¬ p ∣ (x-y)+(y-x)) :
    (x : ZMod p) ≠ y := by
  intro e
  have z := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  apply h
  rcases le_total x y with lo|lo
  · rw [Nat.sub_eq_zero_of_le lo,zero_add]
    exact (Nat.modEq_iff_dvd' lo).mp z
  · rw [Nat.sub_eq_zero_of_le lo,add_zero]
    exact (Nat.modEq_iff_dvd' lo).mp z.symm

lemma prime_avoids {p r : ℕ} (pp : p.Prime) (pr : r.Prime) (lt : p < r) :
    ¬ p ∣ r := fun h => lt.ne ((pr.dvd_iff_eq pp.ne_one).mp h).symm

/-- Two distinct classes are lost for v when both v and the value of
the affine expression (J*v+W-A)/D must be primes larger than p. -/
lemma remove_classes {D A J W p : ℕ} (pp : p.Prime) (big : D < p)
    (pd : 0 < D) (admissible : ¬ p ∣ J*((A-W)+(W-A))) :
    ∃ R : Finset ℕ, R.card=2 ∧ (∀ i ∈ R,i < p) ∧
      ∀ v : ℕ,v.Prime → p < v →
      (∃ r : ℕ,r.Prime ∧ p < r ∧ A+D*r=W+J*v) → v%p ∉ R := by
  let _ : Fact p.Prime := ⟨pp⟩
  have j : (J:ZMod p) ≠ 0 := fun h =>
    admissible (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff _ _).mp h) _)
  have diff : (A:ZMod p) ≠ W := difference_cast
    (fun h => admissible (dvd_mul_of_dvd_right h J))
  let t : ZMod p := ((A:ZMod p)-W)/J
  have non : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr diff) j
  have distinct : 0 ≠ t.val := by
    intro z
    have nz : (t.val:ZMod p)=0 := by rw [← z];simp
    exact non (by rwa [ZMod.natCast_zmod_val] at nz)
  refine ⟨{0,t.val},by simp [distinct],?_,?_⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact pp.pos
    · exact ZMod.val_lt _
  intro v pv high sol hit
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with zero|same
  · exact prime_avoids pp pv high (Nat.dvd_of_mod_eq_zero zero)
  obtain ⟨r,pr,larger,eq⟩ := sol
  have t_eq : (v:ZMod p)=t := ZMod.val_injective p ((ZMod.val_natCast _ _).trans same)
  have mul : (J:ZMod p)*v = (A:ZMod p)-W := by
    rw [t_eq]
    exact mul_div_cancel₀ _ j
  have g := congrArg (fun i : ℕ => (i:ZMod p)) eq
  push_cast at g
  have rhs : (W:ZMod p)+J*v=A := by rw [mul];ring
  have killed : (D:ZMod p)*r=0 := by
    rw [rhs] at g
    exact add_left_cancel (g.trans (add_zero _).symm)
  have dp : p ∣ D*r := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_mul];exact killed)
  rcases pp.dvd_mul.mp dp with d|d
  · exact big.not_ge (Nat.le_of_dvd pd d)
  · exact prime_avoids pp pr larger d

set_option maxHeartbeats 1500000 in
lemma pair_window (t j : ℕ) (lowj : 2^(8*t) ≤ j) (highj : j ≤ 2^(8*(t+1)))
    (ht : 128 ≤ t) (power : t^8 ≤ 2^t) :
    let b : ℕ := j*4
    let w : ℕ := 16*t
    let M : ℕ := 2^(6*t)
    let Z : ℕ := 2^M
    let U : ℕ := 2^(10*t)
    let V : ℕ := 2^j
    euler (2^w+1).primesBelow ≤ (2*(w:ℝ))^4 →
    euler (2^M+1).primesBelow ≤ (2*(M:ℝ))^4 →
    ∀ A D J B N : ℕ,0 < D → D ≤ 2^w → 0 < J → B ≠ A →
    J*((A-B)+(B-A)) ≤ 2^(4*b) →
    ∀ F : Finset ℕ, (∀ v ∈ F,v < N ∧ v.Prime ∧ Z < v ∧
      ∃ r : ℕ,r.Prime ∧ Z < r ∧ A+D*r=B+J*v) →
    U*F.card ≤ 2*N+V := by
  intro b w M Z U V upper all A D J B N pd low pj ne cap F good
  obtain ⟨wm,_,fee,tail,small_rounding⟩ := scale_budget t ht power
  have scale : 8*b ≤ 2^w := by
    calc
      _ = 2^5*j := by unfold b;ring
      _ ≤ 2^5*2^(8*(t+1)) := Nat.mul_le_mul_left _ highj
      _ ≤ _ := by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by unfold w;omega)
  have rounding : U*(1+2^M*2)^(2^t) ≤ V :=
    small_rounding.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.pow_le_pow_right (by decide) (Nat.sub_le (8*t) 2)).trans lowj))
  have pw : 0 < w := by unfold w;omega
  have pos : 0 < J*((A-B)+(B-A)) := Nat.mul_pos pj (by omega)
  refine count_residues (N:=N) (M:=M) (b:=b) (w:=w) (L:=2^t)
    (Nat.le_self_pow pw.ne' 2) wm pw cap pos scale upper all fee tail rounding F
    (fun v hv => (good v hv).1) ?_
  intro z prime big hi non
  obtain ⟨R,n,below,omitR⟩ := remove_classes (D:=D) (J:=J) (W:=B) (A:=A)
    prime (low.trans_lt big) pd non
  refine ⟨R,n,below,?_⟩
  intro v hv
  obtain ⟨_,pv,vl,r,pr,rl,eq⟩ := good v hv
  exact omitR v pv (hi.trans_lt vl) ⟨r,pr,hi.trans_lt rl,eq⟩

lemma coarse_limits {j t : ℕ} (ht : 128 ≤ t) (hj : Nat.log 256 j=t) :
    1 ≤ j ∧ 2^(8*t) ≤ j+1 ∧ j+1 ≤ 2^(8*(t+1)) := by
  have pos : j ≠ 0 := by
    intro no
    rw [no,Nat.log_zero_right] at hj
    omega
  have lo := Nat.pow_log_le_self 256 pos
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 256) j
  rw [hj] at lo hi
  rw [pow_mul,pow_mul]
  exact ⟨Nat.one_le_iff_ne_zero.mpr pos,le_trans lo (Nat.le_succ _),hi⟩

lemma dyadic_chebyshev (b : ℕ) (hb : 4 ≤ b) :
    2^b < 2*b*Nat.primeCounting (2^b) := by
  have step (n : ℕ) (hn : 4 ≤ n) : 2*(n+1) < 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];omega
  let N : ℕ := 2^b
  have big : 2*(b+1)<N := step b hb
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : Real.log (N:ℝ) = b*Real.log 2 := by
    unfold N
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have lo : 0 < Real.log (N:ℝ) := by rw [e]; positivity
  have high : Real.log ((N:ℝ)+1) ≤ ((b:ℝ)+1)*Real.log 2 := by
    have v : (N:ℝ)+1 ≤ 2^(b+1) := by
      exact_mod_cast (show N+1 ≤ 2^(b+1) by rw [pow_succ];unfold N at *;omega)
    exact (Real.log_le_log (by positivity) v).trans_eq (by rw [Real.log_pow,Nat.cast_add,
      Nat.cast_one])
  have count := (div_le_iff₀ lo).mp (Chebyshev.pi_ge N)
  rw [e] at count
  have size : (N:ℝ) ≤ (N.primeCounting:ℝ)*b+((b:ℝ)+1) := by
    apply le_of_mul_le_mul_right _ l
    linarith only [count,high]
  have card : N ≤ N.primeCounting*b+(b+1) := by
    exact_mod_cast size
  change N < 2*b*N.primeCounting
  rw [mul_assoc,mul_comm b N.primeCounting]
  omega

lemma window_cost {j t N : ℕ} (big : 128 ≤ t) (ht : Nat.log 256 j=t)
    (hn : Nat.log 16 N=j) (pos : 0<N) :
    2^(2^(6*t)) ≤ 2^(j+1) ∧ 2^(10*t)*2^(j+1) ≤ N ∧
    j+1 ≤ 2^(8*(t+1)) := by
  obtain ⟨_,lo,hi⟩ := coarse_limits big ht
  have hj : 8*t ≤ j := by have := Nat.lt_two_pow_self (n:=8*t);omega
  have mx : 2^(6*t) ≤ j+1 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 6*t ≤ 8*t)).trans lo
  refine ⟨Nat.pow_le_pow_right (by decide) mx,?_,hi⟩
  have low : 16^j ≤ N := by rw [←hn];exact Nat.pow_log_le_self 16 pos.ne'
  rw [←pow_add]
  refine le_trans ?_ low
  rw [show (16:ℕ)^j=2^(4*j) by rw [pow_mul];rfl]
  exact Nat.pow_le_pow_right (by decide) (by omega)

-- Charging a complete prime interval to its even samples
open OMA.S_oeis_a092937 Finset Real Filter
open scoped Topology

noncomputable def prevP (m : ℕ) : ℕ := sSup {p : ℕ | p < m ∧ p.Prime}
noncomputable def nextP (m : ℕ) : ℕ := sInf {p : ℕ | m < p ∧ p.Prime}
def sample (n : ℕ) : Finset ℕ := Icc 2 (10^n/2)
noncomputable def gap (k : ℕ) := surroundingPrimeGap (2*k)
noncomputable def reciprocal (k : ℕ) : ℝ := (gap k:ℝ)⁻¹

lemma next_spec (m : ℕ) : m < nextP m ∧ (nextP m).Prime := by
  obtain ⟨p,hi,hp⟩ := Nat.exists_infinite_primes (m+1)
  exact Nat.sInf_mem (s:={p : ℕ | m<p ∧ p.Prime}) ⟨p,hi,hp⟩

lemma prev_spec {m : ℕ} (hi : 2 < m) : prevP m < m ∧ (prevP m).Prime := by
  have ne : {p : ℕ | p < m ∧ p.Prime}.Nonempty := ⟨2,hi,Nat.prime_two⟩
  exact Nat.sSup_mem ne ⟨m,fun _ h => h.1.le⟩

lemma within_gap {p x : ℕ} (hp : p.Prime) (low : p < x) (high : x < nextP p) :
    prevP x = p ∧ nextP x = nextP p := by
  have p2 := hp.two_le
  have v := prev_spec (show 2 < x by omega)
  have w := next_spec x
  have r := next_spec p
  constructor
  · apply le_antisymm
    · by_contra! h
      have e : nextP p ≤ prevP x :=
        Nat.sInf_le (s:={q : ℕ | p < q ∧ q.Prime}) ⟨h,v.2⟩
      omega
    · exact le_csSup (s:={q : ℕ | q < x ∧ q.Prime}) ⟨x,fun _ h => h.1.le⟩
        (show p ∈ {q : ℕ | q < x ∧ q.Prime} from ⟨low,hp⟩)
  · exact le_antisymm (Nat.sInf_le (s:={q : ℕ | x < q ∧ q.Prime}) ⟨high,r.2⟩)
      (Nat.sInf_le (s:={q : ℕ | p < q ∧ q.Prime}) ⟨low.trans w.1,w.2⟩)

lemma complete_interval {n p : ℕ} (hp : p.Prime) (odd : 2 < p) (room : 2*p ≤ 10^n) :
    (1:ℝ)/2 ≤ ∑ k ∈ sample n with prevP (2*k)=p,reciprocal k := by
  let q := nextP p
  have hi := next_spec p
  obtain ⟨v,vp,pv,vu⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have qle : q ≤ 2*p :=
    (Nat.sInf_le (s:={r : ℕ | p < r ∧ r.Prime}) ⟨pv,vp⟩).trans vu
  have pq : p < q := hi.1
  have a : p%2=1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have b : q%2=1 := (hi.2.eq_two_or_odd).resolve_left (by omega)
  let I := Icc (p/2+1) (q/2)
  have data (k : ℕ) (hk : k ∈ I) :
      k ∈ sample n ∧ prevP (2*k)=p ∧ gap k=q-p := by
    obtain ⟨l,h⟩ := mem_Icc.mp hk
    have r := within_gap hp (show p<2*k by omega) (show 2*k<q by omega)
    refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,r.1,?_⟩
    change nextP (2*k)-prevP (2*k)=q-p
    rw [r.1,r.2]
  have sub : I ⊆ {k ∈ sample n | prevP (2*k)=p} :=
    fun k h => mem_filter.mpr ⟨(data k h).1,(data k h).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ =>
    show 0 ≤ reciprocal k by unfold reciprocal;positivity))
  apply le_of_eq
  have exact_count : 2*I.card=q-p := by
    unfold I
    rw [Nat.card_Icc]
    omega
  calc
    _ = ∑ _i ∈ I,((q-p:ℕ):ℝ)⁻¹ := by
      have d : (0:ℝ)<((q-p:ℕ):ℝ) := by exact_mod_cast (show 0 < q-p by omega)
      have h : 2*(I.card:ℝ)=((q-p:ℕ):ℝ) := by exact_mod_cast exact_count
      rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv,div_eq_div_iff (by norm_num) d.ne']
      linarith only [h]
    _ = ∑ k ∈ I,reciprocal k := by
      apply sum_congr rfl
      intro k hk
      unfold reciprocal
      rw [(data k hk).2.2]

lemma lower_energy {n Y : ℕ} (room : 2*Y ≤ 10^n) :
    (Y.primeCounting:ℝ) ≤ 1 + 2*(∑ k ∈ sample n,reciprocal k) := by
  let P := Y.primesLE.erase 2
  have estimate : (P.card:ℝ)*(1/2) ≤ ∑ k ∈ sample n,reciprocal k := by
    calc
      _ = ∑ _p ∈ P,(1:ℝ)/2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, ∑ k ∈ sample n with prevP (2*k)=p,reciprocal k := by
        apply sum_le_sum
        intro p hp
        obtain ⟨ne,h⟩ := mem_erase.mp hp
        obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp h
        have := prime.two_le
        exact complete_interval prime (by omega) (by omega)
      _ ≤ _ := by
        rw [sum_fiberwise_eq_sum_filter (sample n) P (fun k => prevP (2*k))]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => by unfold reciprocal;positivity)
  have count : (Y.primeCounting:ℝ) ≤ P.card+1 := by
    have key := card_le_card (show Y.primesLE ⊆ insert 2 P by
      intro x hx
      by_cases z : x=2
      · simp [z]
      · exact mem_insert_of_mem (mem_erase.mpr ⟨z,hx⟩))
    rw [Nat.primesLE_card_eq_primeCounting] at key
    exact_mod_cast key.trans (card_insert_le _ _)
  linarith only [count,estimate]

-- A simultaneous upper bound for every small positive gap
open Filter Finset Real
open scoped Topology

def endpoints (X d : ℕ) : Finset ℕ := {p ∈ range X | p.Prime ∧ (d+p).Prime}

set_option maxHeartbeats 1100000 in
lemma pair_bound :
    ∃ T : ℕ, 128 ≤ T ∧ ∀ X j t : ℕ, 0<X → T ≤ t → Nat.log 16 X=j → Nat.log 256 j=t →
      ∀ d : ℕ, 0<d → d ≤ 2^t →
      2^(10*t)*(endpoints X d).card ≤ 5*X := by
  obtain ⟨A,up⟩ := euler_upper
  obtain ⟨B,pwr⟩ := eventually_eighth
  refine ⟨A+B+128,by omega,?_⟩
  intro X j t pos ht fg hg d pd hd
  have large : 128 ≤ t := by omega
  obtain ⟨pj,lo,hi⟩ := coarse_limits large hg
  obtain ⟨zv,uv,_⟩ := window_cost large hg fg pos
  let S := endpoints X d
  let Z := 2^(2^(6*t))
  let U := 2^(10*t)
  let V := 2^(j+1)
  let F := S.filter (fun p => Z < p)
  have tall : A ≤ 2^(6*t) := by have := Nat.lt_two_pow_self (n:=6*t);omega
  have fee : 1*((0-d)+(d-0)) ≤ (2:ℕ)^(4*((j+1)*4)) := by
    simp only [Nat.zero_sub,Nat.sub_zero,zero_add,one_mul]
    have tj : 8*t ≤ j := by have := Nat.lt_two_pow_self (n:=8*t);omega
    exact hd.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have pair : U*F.card ≤ 2*X+V := by
    refine pair_window t (j+1) lo hi large (pwr t (by omega)) (up _ (by omega))
      (up _ tall) 0 1 1 d X (by decide) (Nat.one_le_pow _ _ (by decide)) (by decide)
      pd.ne' fee F ?_
    intro p hp
    obtain ⟨s,high⟩ := mem_filter.mp hp
    obtain ⟨px,pp,pr⟩ := mem_filter.mp s
    exact ⟨mem_range.mp px,pp,high,d+p,pr,high.trans_le (by omega),by omega⟩
  let L := S.filter (fun p => ¬Z < p)
  have head : L.card ≤ 2*V := by
    have sub : L ⊆ range (Z+1) := by
      intro p hp
      have h := (mem_filter.mp hp).2
      exact mem_range.mpr (by omega)
    have z : Z ≤ V := zv
    have v : 0<V := by unfold V;positivity
    exact (card_le_card sub).trans ((card_range _).le.trans (by omega))
  have extra : U*L.card ≤ 2*X := by
    have h := Nat.mul_le_mul_left U head
    have e : U*V ≤ X := uv
    rw [show U*(2*V)=2*(U*V) by ring] at h
    omega
  have vn : V ≤ X := (Nat.le_mul_of_pos_left V (show 0<U by unfold U;positivity)).trans uv
  have sz : F.card+L.card=S.card := card_filter_add_card_filter_not (fun p => Z<p)
  change U*S.card ≤ _
  rw [←sz,Nat.mul_add]
  omega

-- Comparing weighted samples to prime-pair counts
open OMA.S_oeis_a092937 Finset Real Filter
open scoped Topology

lemma enclosing {n k : ℕ} (h : k ∈ sample n) :
    prevP (2*k) < 2*k ∧ 2*k < nextP (2*k) ∧ 0 < gap k ∧
      prevP (2*k) ∈ endpoints (10^n) (gap k) := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp h
  have l := prev_spec (by omega : 2 < 2*k)
  have r := next_spec (2*k)
  have e : gap k=nextP (2*k)-prevP (2*k) := rfl
  refine ⟨l.1,r.1,by omega,mem_filter.mpr ⟨mem_range.mpr (by omega),l.2,?_⟩⟩
  rw [e,Nat.sub_add_cancel (by omega)]
  exact r.2

lemma frequency_le (n d : ℕ) :
    gapFrequency n d ≤ (endpoints (10^n) d).card*d := by
  let f := fun k : ℕ => (prevP (2*k),2*k-prevP (2*k))
  let S := {k ∈ sample n | gap k=d}
  have maps : ∀ k ∈ S,f k ∈ endpoints (10^n) d ×ˢ range d := by
    intro k hk
    obtain ⟨h,e⟩ := mem_filter.mp hk
    obtain ⟨l,r,_,p⟩ := enclosing h
    rw [e] at p
    change nextP (2*k)-prevP (2*k)=d at e
    exact mem_product.mpr ⟨p,mem_range.mpr (show 2*k-prevP (2*k) < d by omega)⟩
  have inj : Set.InjOn f S := by
    intro k hk j hj e
    have a := (enclosing (mem_filter.mp hk).1).1
    have b := (enclosing (mem_filter.mp hj).1).1
    have same := congrArg Prod.fst e
    have diff := congrArg Prod.snd e
    change prevP (2*k)=prevP (2*j) at same
    change 2*k-prevP (2*k)=2*j-prevP (2*j) at diff
    omega
  have key := card_le_card_of_injOn f maps inj
  rw [card_product,card_range] at key
  exact key

lemma harmonic_cut (n d K : ℕ) (win : IsMostFrequent n d) (pk : 0<K) :
    (∑ k ∈ sample n,reciprocal k) ≤
      gapFrequency n d*(1+log K)+(10:ℝ)^n/K := by
  let S := sample n
  let A := Icc 1 K
  let M := (gapFrequency n d:ℝ)
  have short : (∑ k ∈ S with gap k ∈ A,reciprocal k) ≤ M*(1+log K) := by
    calc
      _ = ∑ j ∈ A,∑ k ∈ S with gap k=j,reciprocal k :=
        (sum_fiberwise_eq_sum_filter S A gap reciprocal).symm
      _ ≤ ∑ j ∈ A,M*(j:ℝ)⁻¹ := by
        apply sum_le_sum
        intro j _
        calc
          _ = ∑ _k ∈ S with gap _k=j,(j:ℝ)⁻¹ := by
            apply sum_congr rfl
            intro k h
            unfold reciprocal
            rw [(mem_filter.mp h).2]
          _ = (gapFrequency n j:ℝ)*(j:ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul];rfl
          _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (win.1 j)) (by positivity)
      _ ≤ _ := by
        rw [←mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by unfold M;positivity)
        have h := harmonic_le_one_add_log K
        rw [harmonic_eq_sum_Icc] at h
        push_cast at h
        exact h
  have long : (∑ k ∈ S with gap k ∉ A,reciprocal k) ≤ (10:ℝ)^n/K := by
    let T := {k ∈ S | gap k ∉ A}
    have bound : T.card ≤ 10^n := by
      have h : S.card ≤ 10^n := by
        unfold S sample
        rw [Nat.card_Icc]
        have nz := Nat.zero_le (10^n)
        omega
      exact (card_filter_le _ _).trans h
    calc
      _ ≤ ∑ _k ∈ T,(K:ℝ)⁻¹ := by
        apply sum_le_sum
        intro k hk
        obtain ⟨h,ne⟩ := mem_filter.mp hk
        have p := (enclosing h).2.2.1
        have gt : K < gap k := lt_of_not_ge (fun le => ne (mem_Icc.mpr ⟨p,le⟩))
        unfold reciprocal
        rw [←one_div,←one_div]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast gt.le)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)
  rw [←sum_filter_add_sum_filter_not S (fun k => gap k ∈ A)]
  exact add_le_add short long

-- A forced lower bound for the maximum frequency
open OMA.S_oeis_a092937 Finset Real Filter
open scoped Topology

lemma dyadic_cutoff {X j : ℕ} (pos : 0<X) (ge : 2 ≤ j) (hj : Nat.log 16 X=j) :
    ∃ Y : ℕ, 2*Y ≤ X ∧ X < 256*j*Y.primeCounting := by
  let b := 4*j-1
  let Y := 2^b
  have key : 2*Y=16^j := by
    unfold Y b
    rw [←pow_succ',show 4*j-1+1=4*j by omega,pow_mul]
    rfl
  have low : 16^j ≤ X := by rw [←hj]; exact Nat.pow_log_le_self _ pos.ne'
  have high := Nat.lt_pow_succ_log_self (by decide : 1 < 16) X
  rw [hj,pow_succ,←key] at high
  refine ⟨Y,key.le.trans low,?_⟩
  have h : Y < 2*b*Y.primeCounting := dyadic_chebyshev b (by unfold b;omega)
  have e : 2*b ≤ 8*j := by unfold b;omega
  have h' := h.trans_le (Nat.mul_le_mul_right _ e)
  calc
    X < 32*Y := by omega
    _ ≤ 32*(8*j*Y.primeCounting) := Nat.mul_le_mul_left _ h'.le
    _ = _ := by ring

lemma required_mass {n d j K : ℕ} (win : IsMostFrequent n d) (pk : 0<K)
    (ge : 2 ≤ j) (hj : Nat.log 16 (10^n)=j) :
    (10:ℝ)^n < 256*j*(1+2*(gapFrequency n d*(1+log K)+(10:ℝ)^n/K)) := by
  obtain ⟨Y,room,many⟩ := dyadic_cutoff (by positivity) ge hj
  have p : (10:ℝ)^n < 256*j*Y.primeCounting := by exact_mod_cast many
  have h := lower_energy (n:=n) room
  have a := harmonic_cut n d K win pk
  refine p.trans_le ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h,a]

lemma small_frequency {n d t : ℕ} (hd : d ≤ 2^t)
    (pairs : 2^(10*t)*(endpoints (10^n) d).card ≤ 5*10^n) :
    (2:ℝ)^(9*t)*gapFrequency n d ≤ 5*(10:ℝ)^n := by
  have estimate : 2^(9*t)*gapFrequency n d ≤ 5*10^n := by
    calc
      _ ≤ 2^(9*t)*((endpoints (10^n) d).card*2^t) :=
        Nat.mul_le_mul_left _ ((frequency_le n d).trans (Nat.mul_le_mul_left _ hd))
      _ = 2^(10*t)*(endpoints (10^n) d).card := by
        rw [show 10*t=9*t+t by omega,pow_add]
        ring
      _ ≤ _ := pairs
  exact_mod_cast estimate

lemma log_cap (t : ℕ) : log ((2^(9*t):ℕ):ℝ) ≤ 9*t := by
  push_cast
  rw [Real.log_pow]
  push_cast
  have h : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 9*t)).trans (by simp)

lemma separated_scales {j t : ℕ} (big : 128 ≤ t) (hi : j+1 ≤ 2^(8*(t+1))) :
    (256:ℝ)*j*(13+90*t) ≤ 2^(9*t) := by
  have scale : 256*256*(13+90*t) ≤ 2^t := by
    clear hi
    induction t,big using Nat.le_induction with
    | base => decide
    | succ t ht h => rw [pow_succ];omega
  have j' : j ≤ 2^(8*t)*256 := by
    rw [show 8*(t+1)=8*t+8 by omega,pow_add] at hi
    omega
  have goal : 256*j*(13+90*t) ≤ 2^(9*t) := by
    calc
      _ ≤ 256*(2^(8*t)*256)*(13+90*t) := by gcongr
      _ = 2^(8*t)*(256*256*(13+90*t)) := by ring
      _ ≤ 2^(8*t)*2^t := Nat.mul_le_mul_left _ scale
      _ = _ := by rw [←pow_add,show 8*t+t=9*t by omega]
  exact_mod_cast goal

-- Divergence of the most frequent surrounding gap
open OMA.S_oeis_a092937 Finset Real Filter
open scoped Topology

lemma compare_cost {X F K t : ℝ} (pf : 0 ≤ F) (pk : 0<K) (pt : 0 ≤ t)
    (small : K*F ≤ 5*X) (low : K ≤ X) (cost : log K ≤ 9*t) :
    K*(1+2*(F*(1+log K)+X/K)) ≤ (13+90*t)*X := by
  have a := mul_le_mul_of_nonneg_left cost (mul_nonneg pk.le pf)
  have b := mul_le_mul_of_nonneg_right small pt
  have eq : K*(X/K)=X := mul_div_cancel₀ _ pk.ne'
  linarith only [small,low,a,b,eq]

theorem threshold :
    ∃ T : ℕ, ∀ n j t : ℕ, T ≤ t → Nat.log 16 (10^n)=j → Nat.log 256 j=t →
      ∀ d : ℕ, IsMostFrequent n d → 2^t < d := by
  obtain ⟨T,hT,estimate⟩ := pair_bound
  refine ⟨T,?_⟩
  intro n j t ht hj hg d win
  have high : 128 ≤ t := hT.trans ht
  have pos : 0 < (10:ℕ)^n := by positivity
  obtain ⟨_,lo,hi⟩ := coarse_limits high hg
  have pj : 2 ≤ j := by
    have u := Nat.lt_two_pow_self (n:=8*t)
    omega
  by_contra! small
  let X := (10:ℝ)^n
  let K := (2:ℝ)^(9*t)
  let F := (gapFrequency n d:ℝ)
  have px : 0<X := by unfold X;positivity
  have pk : 0<K := by unfold K;positivity
  have pf : 0 ≤ F := Nat.cast_nonneg _
  have cut : K*F ≤ 5*X := by
    by_cases z : d=0
    · have e : gapFrequency n d=0 := by
        have a := frequency_le n d
        exact Nat.eq_zero_of_le_zero (a.trans (by rw [z,mul_zero]))
      unfold F
      rw [e,Nat.cast_zero,mul_zero]
      positivity
    · exact small_frequency small (estimate _ _ _ pos ht hj hg d (Nat.pos_of_ne_zero z) small)
  have le : K ≤ X := by
    obtain ⟨_,u,_⟩ := window_cost high hg hj pos
    have a : 2^(9*t) ≤ (10:ℕ)^n :=
      (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 9*t ≤ 10*t)).trans
        ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(j+1))).trans u)
    unfold K X
    exact_mod_cast a
  have logk : log K ≤ 9*t := by simpa [K] using log_cap t
  have upper := compare_cost pf pk (Nat.cast_nonneg t) cut le logk
  have req : X < 256*j*(1+2*(F*(1+log K)+X/K)) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      required_mass win (by positivity : (0:ℕ)<2^(9*t)) pj hj
  have g := mul_le_mul_of_nonneg_left upper (show (0:ℝ) ≤ 256*j by positivity)
  have k : (256:ℝ)*j*(13+90*t) ≤ K := separated_scales high hi
  linarith only [g,mul_lt_mul_of_pos_left req pk,mul_le_mul_of_nonneg_right k px.le]

theorem diverges : OMA.R_oeis_a092937_R1.H2 := by
  obtain ⟨T,h⟩ := threshold
  intro N
  filter_upwards [eventually_ge_atTop (4*256^(T+N))] with n hn
  intro d hd
  let j := Nat.log 16 (10^n)
  let t := Nat.log 256 j
  have key : 16^(256^(T+N)) ≤ (10:ℕ)^n := by
    rw [show (16:ℕ)^(256^(T+N)) = 2^(4*256^(T+N)) by rw [pow_mul];rfl]
    exact (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hn).trans
      (Nat.pow_le_pow_left (by decide) _)
  have big : T+N ≤ t := Nat.le_log_of_pow_le (by decide : 1<256)
    (Nat.le_log_of_pow_le (by decide : 1<16) key)
  have high := h n j t (by omega) rfl rfl d hd
  have := Nat.lt_two_pow_self (n:=t)
  omega

end GapGrowth

theorem OMA.solution : OMA.R_oeis_a092937_R1.H2 := by
  exact GapGrowth.diverges
