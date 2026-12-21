import FormalConjectures.ErdosProblems.«409»
import Mathlib

/-!
# Prime factors shared along the divisor-sum iteration

For any r consecutive composite inputs of the map x ↦ σ(x)−1, let y
be the value after the r steps. Write R for the logarithm of the ratio
of the product of the r inputs to their lcm. Thus R measures prime
powers shared between inputs. We prove both bounds

    0 ≤ r log y − R ≤ R + 50 √y,
    0 ≤ r log y − R ≤ (36 + 15 √log y) √y.

They hold without a termination assumption. In particular a stretch
with pairwise coprime inputs has length O(√y / log y). The second
bound estimates any length up to additive error o(√y).

The first estimate charges log y − 2 log p, for p the least prime
factor of x, to a fourth-root increment. The sum telescopes. Only a
single copy of each small prime is needed in a common multiple after
stripping the cofactors. The second estimate uses two copies of an
lcm table up to √y √log y and takes care of large jumps separately.

With termination as assumed in the question, define P by adding all
positive displacements to n. Taking R over the advancing terms, our
answer is (√P + R) / √log P. In fact c = o(√P) if and only if
R = o(√P log P). This is a bound in terms of arithmetic data of the
orbit. Termination and control of P in terms of n alone remain open.
-/

open Finset Real Filter
open scoped ArithmeticFunction.sigma Nat Asymptotics

namespace OrbitFactors

def nextTerm (x : ℕ) := (∑ d ∈ x.divisors, d) - 1

lemma next_eq : nextTerm = fun x ↦ σ 1 x - 1 := by
  funext x
  rw [nextTerm,ArithmeticFunction.sigma_one_apply]

lemma grows {x : ℕ} (hx : 1 < x) : x ≤ nextTerm x := by
  have hs : ({x,1} : Finset ℕ) ⊆ x.divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl <;> exact Nat.mem_divisors.mpr ⟨by simp,by omega⟩
  have h := sum_le_sum_of_subset (f:=id) hs
  simp [ne_of_gt hx] at h
  unfold nextTerm
  omega

lemma divisor_jump {x q : ℕ} (hd : q ∣ x) (hq : 1 < q) (hx : q < x) :
    x + q ≤ nextTerm x := by
  have hs : ({q,x,1} : Finset ℕ) ⊆ x.divisors := by
    intro d he
    simp only [mem_insert,mem_singleton] at he
    apply Nat.mem_divisors.mpr
    exact ⟨by rcases he with rfl|rfl|rfl <;> simp_all only [one_dvd,dvd_refl],by omega⟩
  have h := sum_le_sum_of_subset (f:=id) hs
  simp [hx.ne,ne_of_gt hq,show x ≠ 1 by omega] at h
  unfold nextTerm
  omega

def Stretch (n r : ℕ) := ∀ i < r, ¬ (nextTerm^[i] n).Prime

lemma above {n : ℕ} (hn : 1 < n) (i : ℕ) : n ≤ nextTerm^[i] n := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (grows (hn.trans_le ih))

lemma sorted {n : ℕ} (hn : 1<n) : Monotone (fun i : ℕ ↦ nextTerm^[i] n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Function.iterate_succ_apply']
  exact grows (hn.trans_le (above hn i))

lemma factors {x : ℕ} (hx : 1<x) (hn : ¬x.Prime) :
    ∃ p q : ℕ, p = x.minFac ∧ 1<p ∧ p≤q ∧ x=p*q ∧ x+q≤nextTerm x := by
  let p := x.minFac
  have hp : 1 < p := (Nat.minFac_prime (by omega : x≠1)).one_lt
  obtain ⟨q,hq⟩ : p ∣ x := Nat.minFac_dvd x
  have h₁ : p^2 ≤ x := Nat.minFac_sq_le_self (by omega) hn
  have h₂ : p ≤ q := by nlinarith
  exact ⟨p,q,rfl,hp,h₂,hq,divisor_jump (by rw [hq]; exact dvd_mul_left _ _)
    (by omega) (by nlinarith)⟩

lemma advances {x : ℕ} (hx : 1<x) (hn : ¬x.Prime) : x < nextTerm x := by
  obtain ⟨p,q,_,hp,hq,_,hu⟩ := factors hx hn
  omega

lemma distinct {n r : ℕ} (hn : 1<n) (hs : Stretch n r) :
    Set.InjOn (fun i ↦ nextTerm^[i] n) ↑(range r) := by
  apply StrictMonoOn.injOn
  intro i hi j _ hij
  refine lt_of_lt_of_le ?_ (sorted hn (Nat.succ_le_of_lt hij))
  dsimp only
  rw [Function.iterate_succ_apply']
  exact advances (hn.trans_le (above hn i)) (hs i (mem_range.mp hi))

lemma sqrt_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) :
    b-a ≤ 3*√a * (√b-√a) := by
  have h₁ : √b ≤ 2*√a := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt ha]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (ha.trans hab),
    mul_le_mul_of_nonneg_right (show √b + √a ≤ 3*√a by linarith)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))]

/-- The fourth-root increment controls the reciprocal square root
of the least prime factor, even far from the balanced case. -/
lemma jump {p x z q : ℝ} (hp : 1<p) (hq : p≤q) (hx : x=p*q) (hz : x+q≤z) :
    1 ≤ 9*√p * (√√z-√√x) := by
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  have hx' : 0 < x := hx.symm ▸ mul_pos hp' hq'
  have h₁ : x ≤ x+q := by linarith
  have h₂ : x+q ≤ 2*x := by nlinarith
  have h₃ := sqrt_step hx'.le h₁ h₂
  have h₄ := sqrt_step (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h₁)
    (show √(x+q) ≤ 2*√x by rw [Real.sqrt_le_left (by positivity)]; nlinarith [Real.sq_sqrt hx'.le])
  have h₅ : √√(x+q) ≤ √√z := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hz)
  have h₆ : q ≤ 9*√x * √√x * (√√z - √√x) := by
    linarith only [h₃,mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 3*√x),
      mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 9*√x*√√x)]
  have h₇ : √p ≤ √√x :=
    Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le (by nlinarith))
  have h₈ : 0 < √x * √√x := by positivity
  have h₉ : √√x * (√x * √√x) = x := by
    rw [← mul_assoc,mul_comm (√√x),mul_assoc,Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt hx'.le]
  have ht : √p ≤ 9*p * (√√z-√√x) := by
    apply h₇.trans
    apply le_of_mul_le_mul_right _ h₈
    linarith only [h₉,hx,mul_le_mul_of_nonneg_left h₆ hp'.le]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp')
  rw [one_mul]
  exact ht.trans_eq (by
    nth_rw 1 [← Real.mul_self_sqrt hp'.le]
    ring)

lemma local_cost {x : ℕ} (hx : 1<x) (hn : ¬x.Prime) {y : ℝ} (hy : 0<y) :
    log y ≤ 2*log (x.minFac:ℝ) + 36*√√y * (√√(nextTerm x:ℝ) - √√(x:ℝ)) := by
  obtain ⟨p,q,he,hp,hq,hu,hz⟩ := factors hx hn
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp
  have h := jump hp' (show (p:ℝ) ≤ q by exact_mod_cast hq)
    (show (x:ℝ) = p*q by exact_mod_cast hu) (show (x:ℝ) + q ≤ nextTerm x by exact_mod_cast hz)
  have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < √√y / √(p:ℝ))
  rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt (by positivity),
    Real.log_sqrt hy.le, Real.log_sqrt (by positivity)] at h₁
  have h₂ : √√y/√(p:ℝ) ≤ 9*√√y*(√√(nextTerm x:ℝ)-√√(x:ℝ)) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √√y)]
  rw [← he]
  linarith only [h₁,h₂]

end OrbitFactors

/- Comparison of least prime factors and the product/lcm ratio. -/

open Finset Real Filter
open scoped ArithmeticFunction.sigma Nat Asymptotics

namespace OrbitFactors

def inputs (n r : ℕ) : Finset ℕ := (range r).image (fun i ↦ nextTerm^[i] n)

noncomputable def overlap (s : Finset ℕ) :=
  (∑ x ∈ s, log (x:ℝ)) - log (↑(s.lcm id):ℝ)

lemma inside {n r x : ℕ} (hn : 1<n) (hs : Stretch n r) (hx : x ∈ inputs n r) :
    1 < x ∧ ¬ x.Prime ∧ x ≤ nextTerm^[r] n := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h := mem_range.mp hi
  exact ⟨hn.trans_le (above hn i),hs i h,sorted hn h.le⟩

lemma schedule {n r : ℕ} (hn : 1<n) (hs : Stretch n r) (f : ℕ → ℝ) :
    ∑ x ∈ inputs n r, (f (nextTerm x) - f x) = f (nextTerm^[r] n) - f n := by
  rw [inputs,sum_image (distinct hn hs)]
  simp only [← Function.iterate_succ_apply']
  exact sum_range_sub (fun i ↦ f (nextTerm^[i] n)) r

lemma length_cost {n r : ℕ} (hn : 1<n) (hs : Stretch n r) :
    (r:ℝ)*log (nextTerm^[r] n:ℝ) ≤ 2*(∑ x ∈ inputs n r, log (x.minFac:ℝ)) +
      36*√(nextTerm^[r] n:ℝ) := by
  let y : ℝ := nextTerm^[r] n
  have hy : 0 < y := by unfold y; exact_mod_cast (by omega : 0<n).trans_le (above hn r)
  have h₁ := sum_le_sum (s:=inputs n r) fun x hx ↦
    local_cost (inside hn hs hx).1 (inside hn hs hx).2.1 hy
  have h₂ : (inputs n r).card = r := by rw [inputs,card_image_of_injOn (distinct hn hs),card_range]
  rw [sum_const,h₂,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,
    schedule hn hs (fun x ↦ √√(x:ℝ))] at h₁
  apply h₁.trans
  change _ ≤ 2*_ + 36*√y
  apply add_le_add_right
  calc
    _ ≤ 36 * √√y * √√y := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sub_le_self _ (by positivity)
    _ = _ := by rw [mul_assoc,Real.mul_self_sqrt (by positivity)]

lemma positive_lcm {s : Finset ℕ} (hs : ∀ x ∈ s, 0<x) : 0 < s.lcm id :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun x hx ↦ (hs x hx).ne')

lemma overlap_nonneg {s : Finset ℕ} (hs : ∀ x ∈ s, 0<x) : 0 ≤ overlap s := by
  have hp : 0 < s.prod id := prod_pos hs
  have h : (↑(s.lcm id):ℝ) ≤ (↑(s.prod id):ℝ) :=
    by exact_mod_cast Nat.le_of_dvd hp (lcm_dvd_prod _ _)
  have ht := Real.log_le_log (by exact_mod_cast positive_lcm hs) h
  rw [Nat.cast_prod,Real.log_prod (fun x hx ↦ by exact_mod_cast (hs x hx).ne')] at ht
  exact sub_nonneg.mpr ht

lemma overlap_upper {n r : ℕ} (hn : 1<n) (hs : Stretch n r) :
    overlap (inputs n r) ≤ (r:ℝ)*log (nextTerm^[r] n:ℝ) := by
  unfold overlap
  apply (sub_le_self _ (Real.log_natCast_nonneg _)).trans
  have h₁ := sum_le_sum (s:=inputs n r) fun x hx ↦ Real.log_le_log
    (by exact_mod_cast (Nat.zero_lt_one.trans (inside hn hs hx).1) : 0 < (x:ℝ))
    (by exact_mod_cast (inside hn hs hx).2.2 : (x:ℝ) ≤ nextTerm^[r] n)
  rw [sum_const,inputs,card_image_of_injOn (distinct hn hs),card_range,nsmul_eq_mul] at h₁
  exact h₁

lemma remove_common {s : Finset ℕ} {L : ℕ} {d : ℕ → ℕ} (hL : 0<L)
    (hs : ∀ x ∈ s, 0<x) (hd : ∀ x ∈ s, 0 < d x) (hf : ∀ x ∈ s, x ∣ L*d x) :
    log (↑(s.lcm id):ℝ) ≤ log (L:ℝ) + ∑ x ∈ s, log (d x:ℝ) := by
  have h₁ : s.lcm id ∣ L*∏ x ∈ s, d x := by
    apply Finset.lcm_dvd
    intro x hx
    exact dvd_trans (hf x hx) (mul_dvd_mul_left L (dvd_prod_of_mem _ hx))
  have h₂ := Nat.le_of_dvd (Nat.mul_pos hL (prod_pos hd)) h₁
  have h₃ : (↑(s.lcm id):ℝ) ≤ ↑(L*∏ x ∈ s, d x) := by exact_mod_cast h₂
  have h₄ := Real.log_le_log (by exact_mod_cast positive_lcm hs) h₃
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast (prod_pos hd).ne'),
    Nat.cast_prod, Real.log_prod (fun x hx ↦ by exact_mod_cast (hd x hx).ne')] at h₄
  exact h₄

lemma cheb {t : ℝ} (ht : 0 ≤ t) :
    log (⌊t⌋₊.lcmUpto:ℝ) ≤ 7*t := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) ⌊t⌋₊)
  apply h.trans
  have h₁ : log 4 + 4 ≤ 7 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  exact mul_le_mul h₁ (Nat.floor_le ht) (by positivity) (by norm_num)

lemma divides_table {x : ℕ} {t : ℝ} (hx : 0 < x) (h : (x:ℝ) ≤ t) :
    x ∣ ⌊t⌋₊.lcmUpto := by
  apply dvd_lcm (f:=id)
  exact mem_Icc.mpr ⟨hx,Nat.le_floor h⟩

lemma min_weight {n r : ℕ} (hn : 1<n) (hs : Stretch n r) :
    ∑ x ∈ inputs n r, log (x.minFac:ℝ) ≤ overlap (inputs n r) + 7*√(nextTerm^[r] n:ℝ) := by
  let t := √(nextTerm^[r] n:ℝ)
  let d (x : ℕ) := x/x.minFac
  have h₁ (x : ℕ) (hx : x ∈ inputs n r) : 0 < d x ∧ x ∣ ⌊t⌋₊.lcmUpto*d x ∧
      log (x:ℝ) = log (x.minFac:ℝ) + log (d x:ℝ) := by
    obtain ⟨h₁,h₂,h₃⟩ := inside hn hs hx
    obtain ⟨p,q,he,hp,hq,hu,_⟩ := factors h₁ h₂
    have hq' : d x = q := by
      rw [show d x = x/x.minFac from rfl,← he,hu,Nat.mul_div_cancel_left _ (by omega)]
    have hl : (p:ℝ) ≤ t := Real.le_sqrt_of_sq_le (by
      exact_mod_cast (show p^2 ≤ x by nlinarith).trans h₃)
    rw [hq',← he,hu,Nat.cast_mul,Real.log_mul (by positivity) (by exact_mod_cast (by omega : q≠0))]
    exact ⟨by omega,mul_dvd_mul_right (divides_table (by omega) hl) _,rfl⟩
  have h₂ := remove_common (Nat.lcmUpto_pos ⌊t⌋₊) (s:=inputs n r) (d:=d)
    (fun x hx ↦ Nat.zero_lt_one.trans (inside hn hs hx).1)
    (fun x hx ↦ (h₁ x hx).1) (fun x hx ↦ (h₁ x hx).2.1)
  have h₃ := sum_congr (s₁:=inputs n r) rfl fun x hx ↦ (h₁ x hx).2.2
  rw [sum_add_distrib] at h₃
  unfold overlap
  linarith only [h₂,h₃,cheb (show 0 ≤ t by unfold t; positivity)]

/-- Finitely many steps, no termination or lower cutoff on the
initial composite. Disjoint prime supports give a full log saving. -/
theorem overlap_bound {n r : ℕ} (hn : 1<n) (hs : Stretch n r) :
    (r:ℝ)*log (nextTerm^[r] n:ℝ) ≤ 2*overlap (inputs n r) +
      50*√(nextTerm^[r] n:ℝ) := by
  linarith only [length_cost hn hs,min_weight hn hs]

end OrbitFactors

/- The leading coefficient of the overlap term can be set to one
with a larger additive error. -/

open Finset Real Filter
open scoped ArithmeticFunction.sigma Nat Asymptotics

namespace OrbitFactors

/-- Take T = √y √log y. An input of jump at most T factors into two
integers ≤ T. There are at most y/T other inputs. -/
lemma table_bound {n r : ℕ} (hn : 1<n) (hs : Stretch n r) :
    log (↑((inputs n r).lcm id):ℝ) ≤ 15*(√(nextTerm^[r] n:ℝ)*√(log (nextTerm^[r] n:ℝ))) := by
  let y : ℝ := nextTerm^[r] n
  have hy : 1 < y := by unfold y; exact_mod_cast hn.trans_le (above hn r)
  have hy' : 0 ≤ y := by linarith
  have hl := Real.log_pos hy
  let T := √y*√(log y)
  have ht : 0 < T := by unfold T; positivity
  let d (x : ℕ) := if (nextTerm x:ℝ)-x ≤ T then 1 else x
  have h₁ (x : ℕ) (hx : x ∈ inputs n r) : 0 < d x ∧ x ∣ (⌊T⌋₊.lcmUpto)^2 * d x ∧
      T*log (d x:ℝ) ≤ log y*((nextTerm x:ℝ)-x) := by
    obtain ⟨h₁,h₂,h₃⟩ := inside hn hs hx
    have h₄ : (x:ℝ) ≤ y := by unfold y; exact_mod_cast h₃
    obtain ⟨p,q,_,hp,hq,hu,hz⟩ := factors h₁ h₂
    have hv : (x:ℝ) + q ≤ nextTerm x := by exact_mod_cast hz
    unfold d
    split
    next hb =>
      have hq' : (q:ℝ) ≤ T := by linarith
      have hp' := (show (p:ℝ) ≤ q by exact_mod_cast hq).trans hq'
      rw [mul_one,Nat.cast_one,Real.log_one,mul_zero,sq]
      refine ⟨by decide,?_,mul_nonneg hl.le (by linarith)⟩
      rw [hu]
      exact mul_dvd_mul (divides_table (by omega) hp') (divides_table (by omega) hq')
    next hb =>
      refine ⟨by omega,dvd_mul_left _ _,?_⟩
      rw [mul_comm (log y)]
      exact mul_le_mul (le_of_not_ge hb) (Real.log_le_log (by positivity) h₄)
        (Real.log_natCast_nonneg _) (by linarith)
  have h₂ := remove_common (s:=inputs n r) (d:=d)
    (pow_pos (Nat.lcmUpto_pos ⌊T⌋₊) 2)
    (fun x hx ↦ Nat.zero_lt_one.trans (inside hn hs hx).1)
    (fun x hx ↦ (h₁ x hx).1) (fun x hx ↦ (h₁ x hx).2.1)
  have h₃ := sum_le_sum (s:=inputs n r) fun x hx ↦ (h₁ x hx).2.2
  rw [← mul_sum,← mul_sum,schedule hn hs (fun x ↦ (x:ℝ))] at h₃
  have h₄ : ∑ x ∈ inputs n r, log (d x:ℝ) ≤ T := by
    apply le_of_mul_le_mul_left _ ht
    calc
      _ ≤ log y*(y-n) := h₃
      _ ≤ log y*y := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hl.le
      _ = T*T := by
        unfold T
        rw [← sq,mul_pow,Real.sq_sqrt hy',Real.sq_sqrt hl.le,mul_comm]
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h₂
  change _ ≤ 15*T
  linarith only [h₂,h₄,cheb ht.le]

/-- A uniform approximation to the length with additive error
O(√(y/log y)), complementary to the sharper bound for small overlap. -/
theorem approximation {n r : ℕ} (hn : 1<n) (hs : Stretch n r) :
    (r:ℝ)*log (nextTerm^[r] n:ℝ) ≤ overlap (inputs n r) +
      (36+15*√(log (nextTerm^[r] n:ℝ)))*√(nextTerm^[r] n:ℝ) := by
  have h₁ (x : ℕ) (hx : x ∈ inputs n r) : 2*log (x.minFac:ℝ) ≤ log (x:ℝ) := by
    obtain ⟨h₁,h₂,_⟩ := inside hn hs hx
    have h₃ : 0 < x.minFac := (Nat.minFac_prime (by omega : x≠1)).pos
    have h₄ : (x.minFac:ℝ)^2 ≤ x := by exact_mod_cast Nat.minFac_sq_le_self (by omega) h₂
    have h₅ := Real.log_le_log (by positivity) h₄
    rw [Real.log_pow,Nat.cast_ofNat] at h₅
    exact h₅
  have h₂ := sum_le_sum h₁
  rw [← mul_sum] at h₂
  unfold overlap
  linarith only [h₂,table_bound hn hs,length_cost hn hs]

/-- The ratio is 1 on pairwise coprime sets. -/
lemma overlap_zero {s : Finset ℕ} (hs : ∀ x ∈ s, 0<x)
    (hc : Set.Pairwise (↑s) Nat.Coprime) : overlap s = 0 := by
  have h : s.prod id ∣ s.lcm id := by
    have hz : (∏ x ∈ s, (x:ℤ)) ∣ (↑(s.lcm id):ℤ) := by
      apply Finset.prod_dvd_of_coprime
      · intro i hi j hj hij
        exact (hc hi hj hij).isCoprime
      · intro i hi
        exact_mod_cast (dvd_lcm hi : id i ∣ s.lcm id)
    rw [← Nat.cast_prod] at hz
    exact_mod_cast hz
  have he : s.lcm id = s.prod id := Nat.dvd_antisymm (lcm_dvd_prod _ _) h
  rw [overlap,he,Nat.cast_prod,Real.log_prod (fun x hx ↦ by exact_mod_cast (hs x hx).ne')]
  exact sub_self _

theorem coprime_stretch {n r : ℕ} (hn : 1<n) (hs : Stretch n r)
    (hc : Set.Pairwise (↑(inputs n r)) Nat.Coprime) :
    (r:ℝ)*log (nextTerm^[r] n:ℝ) ≤ 50*√(nextTerm^[r] n:ℝ) := by
  have h := overlap_bound hn hs
  rw [overlap_zero (fun x hx ↦ Nat.zero_lt_one.trans (inside hn hs hx).1) hc,
    mul_zero,zero_add] at h
  exact h

end OrbitFactors

/- Passage to a terminal orbit. -/

open Finset Real Filter
open scoped ArithmeticFunction.sigma Nat Asymptotics

namespace OrbitFactors

def Counts (c : ℕ → ℕ) :=
  ∀ n > 1, IsLeast {r | (nextTerm^[r] n).Prime} (c n)

def advancing (n : ℕ) : Set ℕ := {x | x < nextTerm x ∧ x ∈ Set.range (fun i ↦ nextTerm^[i] n)}

/-- Only the finite case is used under the given hypothesis. -/
noncomputable def terms (n : ℕ) : Finset ℕ := by
  classical
  exact if h : (advancing n).Finite then h.toFinset else ∅

noncomputable def finish (n : ℕ) : ℝ := n + ∑ x ∈ terms n, ((nextTerm x:ℝ)-x)

noncomputable def shared (n : ℕ) : ℝ := overlap (terms n)

lemma before {c : ℕ → ℕ} (hc : Counts c) {n : ℕ} (hn : 1<n) :
    Stretch n (c n) := fun _ hi hp ↦ hi.not_ge ((hc n hn).2 hp)

lemma terms_eq {c : ℕ → ℕ} (hc : Counts c) {n : ℕ} (hn : 1<n) :
    terms n = inputs n (c n) := by
  have hp : (nextTerm^[c n] n).Prime := (hc n hn).1
  have hf : nextTerm (nextTerm^[c n] n) = nextTerm^[c n] n := by
    rw [nextTerm,hp.sum_divisors,Nat.add_sub_cancel]
  have hs : advancing n = ↑(inputs n (c n)) := by
    ext x
    change (x < nextTerm x ∧ ∃ i, nextTerm^[i] n = x) ↔ x ∈ inputs n (c n)
    constructor
    · rintro ⟨hx,i,rfl⟩
      refine mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩
      by_contra! hi
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
      rw [hj,add_comm,Function.iterate_add_apply,Function.iterate_fixed hf,hf] at hx
      exact hx.false
    · intro h
      obtain ⟨hx,hp',_⟩ := inside hn (before hc hn) h
      obtain ⟨i,_,he⟩ := mem_image.mp h
      exact ⟨advances hx hp',i,he⟩
  have ht : (advancing n).Finite := hs.symm ▸ (inputs n (c n)).finite_toSet
  rw [terms,dif_pos ht]
  ext x
  rw [Set.Finite.mem_toFinset,hs,mem_coe]

lemma finish_eq {c : ℕ → ℕ} (hc : Counts c) {n : ℕ} (hn : 1<n) :
    finish n = (nextTerm^[c n] n:ℝ) := by
  rw [finish,terms_eq hc hn,schedule hn (before hc hn) (fun x ↦ (x:ℝ))]
  ring

lemma grows_to_infinity {c : ℕ → ℕ} (hc : Counts c) : Tendsto finish atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  rw [finish_eq hc hn]
  exact_mod_cast above hn (c n)

lemma estimates {c : ℕ → ℕ} (hc : Counts c) {n : ℕ} (hn : 1<n) :
    1 < finish n ∧ 0 ≤ shared n ∧ shared n ≤ (c n:ℝ)*log (finish n) ∧
      (c n:ℝ)*log (finish n) ≤ 2*shared n + 50*√(finish n) := by
  have hs := before hc hn
  rw [finish_eq hc hn,shared,terms_eq hc hn]
  exact ⟨by exact_mod_cast hn.trans_le (above hn (c n)),
    overlap_nonneg (fun x hx ↦ Nat.zero_lt_one.trans (inside hn hs hx).1),
    overlap_upper hn hs,overlap_bound hn hs⟩

/-- A criterion in terms of shared prime powers for a sub-square-root
stopping time. -/
theorem criterion {c : ℕ → ℕ} (hc : Counts c) :
    (fun n ↦ (c n:ℝ)) =o[atTop] (fun n ↦ √(finish n)) ↔
    shared =o[atTop] (fun n ↦ √(finish n) * log (finish n)) := by
  rw [Asymptotics.isLittleO_iff,Asymptotics.isLittleO_iff]
  have ht := Real.tendsto_log_atTop.comp (grows_to_infinity hc)
  constructor
  · intro h u hu
    filter_upwards [eventually_gt_atTop (1:ℕ),h hu] with n hn he
    obtain ⟨hy,hr,h₁,_⟩ := estimates hc hn
    have hl := Real.log_pos hy
    simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg _)] at he
    rw [Real.norm_eq_abs,abs_of_nonneg hr,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      ← mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_right he hl.le)
  · intro h u hu
    filter_upwards [eventually_gt_atTop (1:ℕ),h (show 0<u/4 by positivity),
      ht.eventually_ge_atTop (100/u)] with n hn he hg
    obtain ⟨hy,hr,_,h₁⟩ := estimates hc hn
    have hl := Real.log_pos hy
    rw [Real.norm_eq_abs,abs_of_nonneg hr,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at he
    rw [Real.norm_eq_abs,Nat.abs_cast,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply le_of_mul_le_mul_right _ hl
    have h₂ : 100 ≤ log (finish n)*u := (div_le_iff₀ hu).mp hg
    linarith only [h₁,he,mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg (finish n))]

noncomputable def scale (n : ℕ) : ℝ :=
  (√(finish n) + shared n) / √(log (finish n))

theorem little {c : ℕ → ℕ} (hc : Counts c) :
    (fun n ↦ (c n:ℝ)) =o[atTop] scale := by
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro u hu
  have ht := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp (grows_to_infinity hc))
  filter_upwards [eventually_gt_atTop (1:ℕ),ht.eventually_ge_atTop (50/u)] with n hn hg
  obtain ⟨hy,hr,_,h₁⟩ := estimates hc hn
  have hl := Real.log_pos hy
  have h₂ : 50 ≤ √(log (finish n))*u := (div_le_iff₀ hu).mp hg
  rw [Real.norm_eq_abs,Nat.abs_cast,Real.norm_eq_abs,scale,abs_of_nonneg (by positivity),
    ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hl)
  rw [mul_assoc,Real.mul_self_sqrt hl.le]
  linarith only [h₁,hr,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ √(finish n) + shared n by positivity)]

end OrbitFactors

noncomputable def OMA.answer : ℕ → ℝ := OrbitFactors.scale

theorem OMA.solution :
    Erdos409.erdos_409.variants.sigma_isLittleO.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.variants.sigma_isLittleO := by
  intro h
  rw [h]
  intro c hc
  apply OrbitFactors.little
  unfold OrbitFactors.Counts
  rw [OrbitFactors.next_eq]
  exact hc
