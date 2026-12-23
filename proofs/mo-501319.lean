import OMAStatements.S_mo_501319
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
Reduction R1 for MathOverflow 501319 (Mats Granvik):
Conjunct 1 is proved directly using n = 1 (not representable as xy + yz + zx with x, y, z > 0,
yet oddColumnSum 1 = 1 ≠ 0).
Conjunct 2 is split into:
- H1: exact characterization of the positive zeros of oddColumnSum n as the unrepresented
  integers n ≡ 2 (mod 4);
- H2: finiteness of unrepresented positive integers n ≡ 2 (mod 4) (Chowla 1934 / Siegel 1935).
-/

namespace OMA.R_mo_501319_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    (OMA.S_mo_501319.oddColumnSum n = 0 ↔ n % 4 = 2 ∧ ¬ OMA.S_mo_501319.represented n)

def H2 : Prop :=
  {n : ℕ | 0 < n ∧ n % 4 = 2 ∧ ¬ OMA.S_mo_501319.represented n}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_mo_501319.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro hall
    have hnotrep : ¬ OMA.S_mo_501319.represented 1 := by
      rintro ⟨x, y, z, hx, hy, hz, heq⟩
      nlinarith
    have hzero : OMA.S_mo_501319.oddColumnSum 1 = 0 := hall 1 (by norm_num) hnotrep
    have hone : OMA.S_mo_501319.oddColumnSum 1 = 1 := by
      rw [OMA.S_mo_501319.oddColumnSum]
      have hflt : (Finset.range 2).filter (fun k => k % 2 = 1) = {1} := by decide
      rw [hflt, Finset.sum_singleton, OMA.S_mo_501319.triangle]
      simp
    omega
  · exact h2.subset fun n ⟨hn, hzero⟩ => ⟨hn, (h1 n hn).mp hzero⟩

end OMA.R_mo_501319_R1



-- Column identities and parity proof adapted from Carson1903's reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c460ea2cb0916a49035f21b8630870c7f2dd99ce/reductions/mo-501319.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/294f8cca1027a57bba4fdde089e8eb776ca054a3/proofs/oeis-a389524.lean#L22-L140 (via LTS Wiki)

namespace OMA.P_mo_501319_R1_H1

open Finset
variable {K : Type*} [Field K]

variable {R : Type*} [CommRing R]

private theorem offset_degree (m u k : ℤ) :
    let b := k + 1 - m
    (u + b)^2 + m^2 - b^2 = (u-m)^2 + 2*u + 2*u*k := by dsimp; ring

private theorem cone_strip (q : R) (m u : ℕ) (hm : 0 < m) :
    let l := (((u : ℤ) - m)^2).toNat + 2*u
    (1-q^(2*u)) * (∑ k ∈ range (2*m-1), q^(l + 2*u*k)) =
      q^l - q^((u+m)^2) := by
  dsimp only
  set l := (((u : ℤ)-m)^2).toNat + 2*u with hl
  have htop : l + 2*u*(2*m-1) = (u+m)^2 := by
    rw [hl]
    zify [show 1 ≤ 2*m by omega]
    rw [Int.toNat_of_nonneg (sq_nonneg _)]
    ring
  simp_rw [pow_add, pow_mul q (2*u)]
  rw [← mul_sum, mul_left_comm, mul_neg_geom_sum, mul_sub, mul_one, ← pow_mul, ← pow_add, htop]

private theorem shifted_difference (q : R) (r : ℕ → R) (hr : ∀ j, 0 < j → (1-q^j)*r j = 1)
    (u d : ℕ) (hu : 0 < u) :
    (1-q^d)*(q^u+q^(u+d))*r u*r (u+d) = (1+q^d)*(r u-r (u+d)) := by
  have h := hr (u+d) (by omega)
  rw [pow_add] at h ⊢
  linear_combination (1+q^d)*r u * h - (1+q^d)*r (u+d) * hr u hu

private theorem fixed_sum (q : R) (r : ℕ → R) (hr : ∀ j, 0 < j → (1-q^j)*r j = 1)
    (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    (1-q^(u+v))*r u*r v = r u+r v-1 := by
  rw [pow_add]
  linear_combination q^v*r v * hr u hu + (r u - 1) * hr v hv

private theorem shifted_prefix (f : ℕ → R) (N d : ℕ) :
    ∑ u ∈ range N, (f u - f (d+u)) =
      (∑ u ∈ range d, f u) - ∑ u ∈ range d, f (N+u) := by
  rw [sum_sub_distrib]
  have h : (∑ u ∈ range (d+N), f u) = ∑ u ∈ range (N+d), f u := by rw [Nat.add_comm d N]
  rw [sum_range_add, sum_range_add] at h
  linear_combination -h

/-- Assembly of the three count-side identities at a fixed truncation. Here
w(d) is (-1)^d q^(d*d), h(d) is the partial Lambert sum, and b(d) is
q^d/(1+q^d)^2. All positive indices in the truncation belong to s. -/
private theorem count_theta_assembly {R : Type*} [CommRing R] (s : Finset ℕ)
    (w a b h : ℕ → R) (theta count tau diagonal alternating : R)
    (theta_eq : theta = 1 + 2*∑ d ∈ s, w d)
    (strips : theta*count = -2*diagonal -
      ∑ d ∈ s, w d * (1+5*a d+4*(a d)^2-2*h d))
    (derivative : 4 * ∑ d ∈ s, w d*h d = theta*tau - alternating)
    (divisors : (∑ d ∈ s, w d * (1+10*a d+8*(a d)^2+4*b d)) =
      -4*diagonal - alternating) :
    theta*(1+4*count-2*tau) = 1+8*∑ d ∈ s, w d*b d := by
  have sums : 2*(∑ d ∈ s, w d) - 8*(∑ d ∈ s, w d*b d) -
      4*(∑ d ∈ s, w d * (1+5*a d+4*(a d)^2-2*h d)) -
      8*(∑ d ∈ s, w d*h d) + 2*(∑ d ∈ s, w d*(1+10*a d+8*(a d)^2+4*b d)) = 0 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro d _
    ring
  linear_combination theta_eq + 4*strips + 2*derivative - 2*divisors + sums

private def halfWeight (d e : ℕ) : ℤ :=
  if d < e then (-1 : ℤ)^d * (if d%2=e%2 then 2 else 4*((e : ℤ)-d))
  else if d=e then (-1 : ℤ)^d else 0

private def fullWeight (d e : ℕ) : ℤ :=
  (-1 : ℤ)^e + 4*(if Even d then (e : ℤ) else 0) - 4*(if Even e then (e : ℤ) else 0)

private theorem reflect_weight (d e : ℕ) :
    halfWeight d e + halfWeight e d = fullWeight d e + fullWeight e d := by
  unfold halfWeight fullWeight
  rcases Nat.even_or_odd d with hd | hd <;> rcases Nat.even_or_odd e with he | he
  all_goals
    have hpd := (show (-1 : ℤ)^d = _ from hd.neg_one_pow)
    have hpe := (show (-1 : ℤ)^e = _ from he.neg_one_pow)
    simp only [hpd,hpe, Nat.even_iff] at *
    first | have bd := Nat.odd_iff.mp hd | skip
    first | have be := Nat.odd_iff.mp he | skip
    split_ifs <;> omega

private theorem split_factor_two (n : ℕ) :
    (∑ p ∈ n.divisorsAntidiagonal, if Even p.2 then (p.2 : ℤ) else 0) =
      2*∑ p ∈ n.divisorsAntidiagonal, if Even p.1 then (p.2 : ℤ) else 0 := by
  rw [← sum_filter, ← sum_filter, mul_sum]
  symm
  apply sum_nbij' (fun p => (p.1/2,2*p.2)) (fun p => (2*p.1,p.2/2))
  · rintro ⟨d,e⟩ hp
    obtain ⟨hp,k,hk⟩ := mem_filter.mp hp
    obtain ⟨hd,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    change d*e=n at hd
    change d=k+k at hk
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by
      change d/2*(2*e) = n
      rw [show d/2=k by omega, ← hd,hk]; ring, hn⟩,⟨e,by simp; omega⟩⟩
  · rintro ⟨d,e⟩ hp
    obtain ⟨hp,k,hk⟩ := mem_filter.mp hp
    obtain ⟨hd,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    change d*e=n at hd
    change e=k+k at hk
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by
      change 2*d*(e/2) = n
      rw [show e/2=k by omega, ← hd,hk]; ring, hn⟩,⟨d,by simp; omega⟩⟩
  · rintro ⟨d,e⟩ hp
    obtain ⟨_,k,hk⟩ := mem_filter.mp hp
    change d=k+k at hk
    apply Prod.ext <;> dsimp <;> omega
  · rintro ⟨d,e⟩ hp
    obtain ⟨_,k,hk⟩ := mem_filter.mp hp
    change e=k+k at hk
    apply Prod.ext <;> dsimp <;> omega
  · rintro ⟨d,e⟩ _
    simp

private theorem factor_swap_sum (n : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ p ∈ n.divisorsAntidiagonal, f p.2 p.1 = ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2 := by
  conv_lhs => rw [← Nat.map_swap_divisorsAntidiagonal, sum_map]
  rfl

private theorem divisor_boundary (n : ℕ) :
    (∑ p ∈ n.divisorsAntidiagonal, halfWeight p.1 p.2) =
      ∑ e ∈ n.divisors, ((-1 : ℤ)^e - 2*(if Even e then (e : ℤ) else 0)) := by
  have h := sum_congr (s₁ := n.divisorsAntidiagonal) rfl
    (fun (p : ℕ × ℕ) _ => reflect_weight p.1 p.2)
  simp only [sum_add_distrib] at h
  rw [factor_swap_sum n halfWeight, factor_swap_sum n fullWeight] at h
  have heq : (∑ p ∈ n.divisorsAntidiagonal, halfWeight p.1 p.2) =
      ∑ p ∈ n.divisorsAntidiagonal, fullWeight p.1 p.2 := by omega
  rw [heq, ← Nat.sum_divisorsAntidiagonal' (fun _ e => (-1 : ℤ)^e - 2*(if Even e then (e : ℤ) else 0))]
  simp only [fullWeight,sum_sub_distrib,sum_add_distrib,← mul_sum]
  linarith [split_factor_two n]

/-! Finite Euler products and the parameter specialization at the dual number 1 + ε. -/

private def eulerSum (c : ℕ → R) (x : R) (N : ℕ) := ∑ k ∈ range (N+1), c k*x^k

private theorem euler_step (q x a : R) (c : ℕ → R) (N : ℕ) (hN : q^N = 0)
    (hc : ∀ k, c (k+1)*(1-q^(k+1)) = a*q^k*c k) :
    eulerSum c x N = (1+x*a)*eulerSum c (x*q) N := by
  have hrel (k : ℕ) : c (k+1)*x^(k+1) =
      c (k+1)*(x*q)^(k+1) + (x*a)*(c k*(x*q)^k) := by
    rw [mul_pow,mul_pow]
    have h := hc k
    rw [pow_succ q] at h ⊢
    rw [pow_succ x]
    linear_combination x^k*x*h
  have h : eulerSum c x N - eulerSum c (x*q) N =
      (x*a)*∑ k ∈ range N, c k*(x*q)^k := by
    unfold eulerSum
    rw [sum_range_succ' (fun k => c k*x^k),sum_range_succ' (fun k => c k*(x*q)^k)]
    simp_rw [hrel]
    rw [sum_add_distrib,mul_sum]
    simp
  have hz : (x*a)*(c N*(x*q)^N)=0 := by
    calc
      _ = a*c N*x^(N+1)*q^N := by rw [mul_pow,pow_succ x]; ring
      _ = 0 := by rw [hN,mul_zero]
  have ht : (x*a)*eulerSum c (x*q) N = (x*a)*∑ k ∈ range N, c k*(x*q)^k := by
    rw [eulerSum,sum_range_succ,mul_add,hz,add_zero]
  linear_combination h - ht

private theorem euler_product (q x a : R) (c : ℕ → R) (N : ℕ) (hN : q^N = 0)
    (hc0 : c 0 = 1) (hc : ∀ k, c (k+1)*(1-q^(k+1)) = a*q^k*c k) :
    eulerSum c x N = ∏ j ∈ range N, (1+x*a*q^j) := by
  have shift (k : ℕ) : eulerSum c x N = (∏ j ∈ range k, (1+x*a*q^j)) * eulerSum c (x*q^k) N := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = _ := ih
        _ = _ := by
          conv_lhs => rw [euler_step q (x*q^k) a c N hN hc]
          rw [prod_range_succ,pow_succ q k]
          rw [show x*q^k*q=x*(q^k*q) by ring]
          ring
  have hend : eulerSum c 0 N = 1 := by
    rw [eulerSum,sum_range_succ']
    simp [hc0]
  simpa [hN,hend] using shift N

private theorem normalized_gauss (q x : R) (V c : ℕ → R) (hV0 : V 0=1) (hc0 : c 0=1)
    (hV : ∀ j, (1-q^(j+1))*V (j+1)=V j)
    (hc : ∀ j, (1-q^(j+1))*c (j+1)=q^(j+1)*c j) (n : ℕ) :
    V n * (∏ j ∈ range n, (1+x*q^(j+1))) =
      ∑ k ∈ range (n+1), (c k*x^k)*V (n-k) := by
  let f (d k : ℕ) := (c k*x^k)*V (d-k)
  have main (d : ℕ) : V d * (∏ j ∈ range d, (1+x*q^(j+1))) = ∑ k ∈ range (d+1), f d k := by
    induction d with
    | zero => simp [f,hc0]
    | succ d ih =>
      have cancel : IsUnit (1-q^(d+1)) := by
        have hu (k : ℕ) : IsUnit (V k) := by
          induction k with
          | zero => simp [hV0]
          | succ k hi => exact isUnit_of_mul_isUnit_right ((hV k).symm ▸ hi)
        exact isUnit_of_mul_isUnit_left ((hV d).symm ▸ hu d)
      apply cancel.mul_left_cancel
      rw [prod_range_succ]
      have lhs : (1-q^(d+1))*(V (d+1)*((∏ j ∈ range d, (1+x*q^(j+1)))*(1+x*q^(d+1)))) =
          (1+x*q^(d+1)) * ∑ k ∈ range (d+1), f d k := by
        rw [← ih, ← hV d]; ring
      rw [lhs]
      have mid (k : ℕ) (hk : k<d) :
          (1-q^(d+1))*f (d+1) (k+1) = f d (k+1) + (x*q^(d+1))*f d k := by
        obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show k+1≤d by omega)
        subst d
        have ha : k+1+t+1-(k+1)=t+1 := by omega
        have hb : k+1+t-(k+1)=t := by omega
        have hc' : k+1+t-k=t+1 := by omega
        have he : k+1+t+1=k+1+(t+1) := by omega
        simp only [f,ha,hb,hc',pow_succ x k]
        rw [he,pow_add q (k+1) (t+1)]
        linear_combination c (k+1)*x^k*x * hV t + x^k*x*q^(t+1)*V (t+1) * hc k
      have bot : (1-q^(d+1))*f (d+1) 0=f d 0 := by
        simp only [f,Nat.sub_zero,pow_zero,mul_one]
        linear_combination c 0 * hV d
      have top : (1-q^(d+1))*f (d+1) (d+1)=(x*q^(d+1))*f d d := by
        simp only [f,Nat.sub_self,pow_succ x d]
        linear_combination x^d*x*V 0 * hc d
      have split : ∑ k ∈ range d, (1-q^(d+1))*f (d+1) (k+1) =
          (∑ k ∈ range d, f d (k+1)) + (x*q^(d+1))*∑ k ∈ range d, f d k := by
        rw [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun k hk => mid k (mem_range.mp hk)
      conv_rhs => rw [sum_range_succ,sum_range_succ',mul_add,mul_add,top,bot,mul_sum,split]
      have hstart := sum_range_succ' (f d) d
      have hend := sum_range_succ (f d) d
      linear_combination hstart + (x*q^(d+1))*hend
  exact main n

private def evenInv (v : ℕ → R) (k : ℕ) := ∏ j ∈ range k, v (2*(j+1))
private def oddP (q : R) (k : ℕ) := ∏ j ∈ range k, (1-q^(2*j+1))
private def allInv (v : ℕ → R) (k : ℕ) := ∏ j ∈ range k, v (j+1)
private def thetaW (q : R) (k : ℕ) := (-1)^k*q^(k*k)

private theorem evenInv_step (q : R) (v : ℕ → R)
    (hv : ∀ j, 0 < j → (1-q^j)*v j=1) (k : ℕ) :
    (1-(q^2)^(k+1))*evenInv v (k+1) = evenInv v k := by
  rw [evenInv,prod_range_succ, ← pow_mul, ← evenInv]
  linear_combination (evenInv v k) * hv (2*(k+1)) (by omega)

private theorem odd_tail (q : R) (v : ℕ → R)
    (hv : ∀ j, 0 < j → (1-q^j)*v j=1) (N : ℕ) (hN : q^N=0) (k : ℕ) :
    evenInv v k * (∏ j ∈ range N, (1-q^(2*(k+j)+1))) =
      oddP q N * allInv v (2*k) := by
  have split : oddP q k * (∏ j ∈ range N, (1-q^(2*(k+j)+1))) = oddP q N := by
    unfold oddP
    rw [← prod_range_add (fun j => 1-q^(2*j+1)) k N]
    rw [Nat.add_comm k N, prod_range_add]
    have tail (i : ℕ) : q^(2*(N+i)+1) = 0 := pow_eq_zero_of_le (by omega) hN
    simp [tail]
  have inv : oddP q k * allInv v (2*k) = evenInv v k := by
    clear split
    induction k with
    | zero => simp [oddP,allInv,evenInv]
    | succ k ih =>
      simp only [oddP,allInv,evenInv] at ih ⊢
      rw [show 2*(k+1) = 2*k+1+1 by omega, prod_range_succ _ (2*k+1),
        prod_range_succ _ (2*k),prod_range_succ,prod_range_succ]
      linear_combination (v (2*k+1+1))*ih +
        (∏ j ∈ range k, (1-q^(2*j+1))) * (∏ j ∈ range (2*k), v (j+1)) *
          v (2*k+1+1) * (hv (2*k+1) (by omega))
  rw [← inv, ← split]
  ring

private theorem parameter_sum (q a : R) (v : ℕ → R)
    (hv : ∀ j, 0 < j → (1-q^j)*v j=1) (N : ℕ) (hN : q^N=0) :
    (∑ d ∈ range (N+1), thetaW q d * (evenInv v d *
      ∏ j ∈ range d, (1-a*(q^2)^(j+1)))) =
    oddP q N * ∑ k ∈ range (N+1), a^k*q^(2*k*k+k)*allInv v (2*k) := by
  let E := evenInv v
  let c := fun k : ℕ => q^(k*(k+1))*E k
  have ev := evenInv_step q v hv
  have hc (j : ℕ) : (1-(q^2)^(j+1))*c (j+1)=(q^2)^(j+1)*c j := by
    dsimp [c]
    rw [← pow_mul,show (j+1)*(j+1+1)=2*(j+1)+j*(j+1) by ring,pow_add]
    have h := ev j
    rw [← pow_mul] at h
    linear_combination q^(2*(j+1))*q^(j*(j+1))*h
  let F := fun k r : ℕ => (a^k*q^(2*k*k+k)*E k) *
    ((thetaW q r*E r)*(q^(2*k))^r)
  have gauss (d : ℕ) : thetaW q d * (E d *
      ∏ j ∈ range d, (1-a*(q^2)^(j+1))) =
      ∑ k ∈ range (d+1), F k (d-k) := by
    have hg := normalized_gauss (q^2) (-a) E c (by simp [E,evenInv])
      (by simp [c,E,evenInv]) ev hc d
    simp only [neg_mul,← sub_eq_add_neg] at hg
    rw [hg,mul_sum]
    apply sum_congr rfl
    intro k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
    simp only [F,c,thetaW,Nat.add_sub_cancel_left,pow_add (-1 : R),neg_eq_neg_one_mul a,
      mul_pow, ← pow_mul]
    rw [show (k+r)*(k+r) = k*k + r*r + 2*k*r by ring,pow_add,pow_add,
      show 2*k*k+k=k*k+k*(k+1) by ring,pow_add q (k*k)]
    have hs : (-1:R)^k * (-1)^k = 1 := by rw [← mul_pow]; simp
    linear_combination (a^k*q^(k*k)*q^(r*r)*q^(2*k*r)*q^(k*(k+1))*
      E k*E r*(-1)^r)*hs
  change (∑ d ∈ range (N+1), thetaW q d * (E d * _)) = _
  simp_rw [gauss]
  rw [sum_range_diag_flip, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have extend : (∑ r ∈ range (N+1-k), F k r) = ∑ r ∈ range (N+1), F k r := by
    apply sum_subset_zero_on_sdiff (range_mono (by omega)) _ (fun _ _ => rfl)
    intro r hr
    have hs := mem_sdiff.mp hr
    simp only [mem_range,not_lt] at hs
    have hkr : N ≤ k+r := by omega
    have hle : N ≤ (2*k*k+k)+(r*r)+(2*k*r) := by nlinarith [Nat.le_mul_self r]
    have hz := pow_eq_zero_of_le hle hN
    rw [pow_add,pow_add] at hz
    dsimp [F,thetaW]
    rw [← pow_mul]
    linear_combination (a^k*E k*(-1)^r*E r)*hz
  rw [extend]
  let b := fun r : ℕ => thetaW q r * E r
  have hb (r : ℕ) : b (r+1)*(1-(q^2)^(r+1)) = (-q)*(q^2)^r*b r := by
    dsimp [b,thetaW]
    rw [show (r+1)*(r+1)=r*r+2*r+1 by ring,pow_succ q,pow_add q,pow_succ (-1:R),← pow_mul q 2 r]
    linear_combination -((-1:R)^r*q^(r*r)*q^(2*r)*q) * ev r
  have he := euler_product (q^2) (q^(2*k)) (-q) b N
    (by rw [← pow_mul]; exact pow_eq_zero_of_le (by omega) hN)
    (by simp [b,thetaW,E,evenInv]) hb
  have factor (j : ℕ) : 1+q^(2*k)*(-q)*(q^2)^j = 1-q^(2*(k+j)+1) := by
    rw [← pow_mul,show 2*(k+j)+1=2*k+2*j+1 by ring,pow_succ,pow_add]; ring
  simp_rw [factor] at he
  change (∑ r ∈ range (N+1), (a^k*q^(2*k*k+k)*E k)*(b r*(q^(2*k))^r)) = _
  rw [← mul_sum,← eulerSum,he]
  linear_combination (a^k*q^(2*k*k+k)) * odd_tail q v hv N hN k


private def allP (q x : R) (N : ℕ) := ∏ j ∈ range N, (1+x*q^(j+1))
private def paramP (q a : R) (v : ℕ → R) (N : ℕ) :=
  ∑ d ∈ range (N+1), thetaW q d * (evenInv v d *
    ∏ j ∈ range d, (1-a*(q^2)^(j+1)))

private theorem even_euler (q x : R) (v : ℕ → R)
    (hv : ∀ j, 0 < j → (1-q^j)*v j=1) (N : ℕ) (hN : q^N=0) :
    2 * paramP q (x^2) v N = oddP q N * (allP q x N + allP q (-x) N) := by
  let c := fun j : ℕ => q^(j*(j+1)/2)*allInv v j
  have hc (j : ℕ) : c (j+1)*(1-q^(j+1))=q*q^j*c j := by
    have ht : (j+1)*(j+1+1)/2=j*(j+1)/2+(j+1) := by
      rw [show (j+1)*(j+1+1)=j*(j+1)+(j+1)*2 by ring,Nat.add_mul_div_right _ _ (by decide : 0<2)]
    simp only [c,ht,pow_add,allInv,prod_range_succ]
    have hj := hv (j+1) (by omega)
    rw [pow_succ] at hj
    linear_combination (q^(j*(j+1)/2)*q^j*q*(∏ i ∈ range j, v (i+1)))*hj
  have euler (y : R) : eulerSum c y (N+N+1) = allP q y N := by
    rw [euler_product q y q c _ (pow_eq_zero_of_le (by omega) hN) (by simp [c,allInv]) hc]
    have factor (j : ℕ) : 1+y*q*q^j=1+y*q^(j+1) := by rw [pow_succ]; ring
    simp_rw [factor]
    rw [show N+N+1=N+(N+1) by omega,prod_range_add]
    have tail (j : ℕ) : q^(N+j+1)=0 := pow_eq_zero_of_le (by omega) hN
    simp [tail,allP]
  have pairs (m : ℕ) : (∑ j ∈ range (2*m), (c j*x^j + c j*(-x)^j)) =
      2*∑ k ∈ range m, (x^2)^k*q^(2*k*k+k)*allInv v (2*k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ,mul_add]
      have ht : (2*m)*(2*m+1)/2=2*m*m+m := by
        rw [show (2*m)*(2*m+1)=(2*m*m+m)*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]
      rw [pow_succ (-x) (2*m),pow_succ x (2*m),pow_mul (-x),pow_mul x]
      simp only [neg_sq,c,ht]; ring
  unfold paramP
  rw [parameter_sum q (x^2) v hv N hN,← euler x,← euler (-x)]
  unfold eulerSum
  rw [← sum_add_distrib,show N+N+1+1=2*(N+1) by omega,pairs]
  ring


private theorem oddP_plus (q : R) (v : ℕ → R)
    (hv : ∀ j, 0 < j → (1-q^j)*v j=1) (N : ℕ) (hN : q^N=0) :
    oddP q N * allP q 1 N = 1 := by
  have half (k : ℕ) : allInv v k = (allP q 1 k)*evenInv v k := by
    induction k with
    | zero => simp [allInv,allP,evenInv]
    | succ k ih =>
      simp only [allInv,allP,evenInv,one_mul,prod_range_succ] at ih ⊢
      have he := hv (2*(k+1)) (by omega)
      rw [show 2*(k+1)=(k+1)*2 by omega,pow_mul,sq] at he
      rw [Nat.mul_comm (k+1) 2] at he
      have h := hv (k+1) (by omega)
      rw [ih]
      linear_combination (∏ j ∈ range k, (1+q^(j+1))) * (∏ j ∈ range k, v (2*(j+1))) *
        (v (k+1) * (-he) + (1+q^(k+1))*v (2*(k+1))*h)
  have stab : allInv v (2*N) = allInv v N := by
    unfold allInv
    rw [two_mul,prod_range_add]
    have tail (i : ℕ) : v (N+i+1) = 1 := by
      have h := hv (N+i+1) (by omega)
      simpa [pow_eq_zero_of_le (by omega : N ≤ N+i+1) hN] using h
    simp [tail]
  have h := odd_tail q v hv N hN N
  have tail (i : ℕ) : q^(2*(N+i)+1)=0 := pow_eq_zero_of_le (by omega) hN
  simp only [tail,sub_zero,prod_const_one,mul_one,stab,half N] at h
  have hu : IsUnit (evenInv v N) := by
    clear h
    generalize N = k
    induction k with
    | zero => simp [evenInv]
    | succ k ih =>
      rw [evenInv,prod_range_succ,← evenInv]
      exact ih.mul (isUnit_iff_exists_inv'.mpr ⟨_,hv (2*(k+1)) (by omega)⟩)
  apply hu.mul_right_cancel
  linear_combination -h

private abbrev dconst := TrivSqZeroExt.inlHom R R

private def dvalue (p b : R) : DualNumber R := ⟨p,p*b⟩

private theorem dvalue_prod (p b : ℕ → R) (k : ℕ) :
    (∏ i ∈ range k, dvalue (p i) (b i)) =
      dvalue (∏ i ∈ range k, p i) (∑ i ∈ range k, b i) := by
  induction k with
  | zero => simp only [range_zero,prod_empty,sum_empty]; apply TrivSqZeroExt.ext <;> simp [dvalue]
  | succ k ih =>
    rw [prod_range_succ,ih,prod_range_succ,sum_range_succ]
    apply TrivSqZeroExt.ext
    · rfl
    · change (∏ i ∈ range k, p i)*(p k*b k) + ((∏ i ∈ range k, p i)*(∑ i ∈ range k, b i))*p k = _
      dsimp [dvalue]
      ring

private def partialH (q : R) (v : ℕ → R) (d : ℕ) :=
  ∑ j ∈ range d, q^(2*(j+1))*v (2*(j+1))

private theorem param_dual (q : R) (v : ℕ → R)
    (hv : ∀ j, 0 < j → (1-q^j)*v j=1) (N : ℕ) :
    paramP (dconst q) ((1+DualNumber.eps)^2) (fun j => dconst (v j)) N =
      ∑ d ∈ range (N+1), dvalue (thetaW q d) (-2*partialH q v d) := by
  unfold paramP
  apply sum_congr rfl
  intro d _
  have factor (j : ℕ) : dconst (v (2*(j+1))) *
      (1-(1+DualNumber.eps)^2*((dconst q)^2)^(j+1)) =
      dvalue (1:R) (-2*(q^(2*(j+1))*v (2*(j+1)))) := by
    rw [← pow_mul, ← map_pow]
    apply TrivSqZeroExt.ext <;>
      simp [dvalue,dconst,pow_two]
    · linear_combination hv (2*(j+1)) (by omega)
    · ring
  have w : thetaW (dconst q) d = dconst (thetaW q d) := by simp [thetaW,map_neg,map_pow,map_mul]
  rw [w,evenInv,← prod_mul_distrib]
  simp_rw [factor]
  rw [dvalue_prod]
  simp only [prod_const_one]
  apply TrivSqZeroExt.ext
  · change thetaW q d * 1 = thetaW q d; exact mul_one _
  · change thetaW q d * (1 * _) + 0 * 1 = thetaW q d * _
    simp [partialH,mul_sum]


private theorem factor_dual (q s : R) (v : ℕ → R)
    (hv : ∀ j, 0 < j → (1+s*q^j)*v j=1) (N : ℕ) :
    allP (dconst q) (dconst s*(1+DualNumber.eps)) N =
      dvalue (allP q s N) (∑ j ∈ range N, s*q^(j+1)*v (j+1)) := by
  have factor (j : ℕ) : 1+dconst s*(1+DualNumber.eps)*(dconst q)^(j+1) =
      dvalue (1+s*q^(j+1)) (s*q^(j+1)*v (j+1)) := by
    rw [← map_pow]
    apply TrivSqZeroExt.ext <;> simp [dconst,dvalue]
    linear_combination -(s*q^(j+1)) * hv (j+1) (by omega)
  unfold allP
  simp_rw [factor]
  exact dvalue_prod _ _ _

private theorem differentiated_parameter (q : R) (v u : ℕ → R)
    (hv : ∀ j, 0 < j → (1-q^j)*v j=1) (hu : ∀ j, 0 < j → (1+q^j)*u j=1)
    (N : ℕ) (hN : q^N=0) :
    let theta := oddP q N * allP q (-1) N
    theta = 2*(∑ d ∈ range (N+1), thetaW q d)-1 ∧
    4*(∑ d ∈ range (N+1), thetaW q d * partialH q v d) =
      theta*(∑ j ∈ range N, q^(j+1)*v (j+1)) -
        ∑ j ∈ range N, q^(j+1)*u (j+1) := by
  dsimp only
  have h := even_euler (dconst q) (1+DualNumber.eps) (fun j => dconst (v j))
    (fun j hj => by simpa only [map_sub,map_one,map_mul,map_pow] using congrArg dconst (hv j hj))
    N (by rw [← map_pow,hN,map_zero])
  have hp := factor_dual q 1 u (fun j hj => by simpa using hu j hj) N
  have hm := factor_dual q (-1) v (fun j hj => by simpa [sub_eq_add_neg] using hv j hj) N
  simp only [map_one,one_mul] at hp
  simp only [map_neg,map_one,neg_mul,one_mul,sum_neg_distrib] at hm
  have hodd : oddP (dconst q) N = dconst (oddP q N) := by
    simp [oddP,map_prod,map_sub,map_one,map_pow]
  rw [param_dual q v hv,hp,hm,hodd] at h
  have ha := congrArg TrivSqZeroExt.fst h
  have hb := congrArg TrivSqZeroExt.snd h
  simp only [TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_sum,TrivSqZeroExt.fst_add,
    DualNumber.snd_mul,TrivSqZeroExt.snd_sum,TrivSqZeroExt.snd_add] at ha hb
  have hp1 := oddP_plus q v hv N hN
  change 2 * (∑ d ∈ range (N+1), thetaW q d) = oddP q N * (allP q 1 N + allP q (-1) N) at ha
  constructor
  · linear_combination ha.symm - hp1
  · change 2*(∑ d ∈ range (N+1), thetaW q d * (-2*partialH q v d)) + 0*_ =
        oddP q N*(allP q 1 N * _ + allP q (-1) N * _) + 0*_ at hb
    have sm : (∑ d ∈ range (N+1), thetaW q d * (-2*partialH q v d)) =
        -2*(∑ d ∈ range (N+1), thetaW q d * partialH q v d) := by
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    rw [sm] at hb
    linear_combination -hb - (∑ j ∈ range N, q^(j+1)*u (j+1))*hp1


/-! The two divisor polynomials have equal coefficients on every factorization antidiagonal. -/

private def rhsWeight (e : ℕ) : ℤ := (-1)^e-2*(if Even e then (e:ℤ) else 0)

private theorem sum_pos (F : ℕ → R) (N : ℕ) :
    (∑ e ∈ Ioc 0 N, F e) = ∑ j ∈ range N, F (j+1) := by
  apply sum_nbij' (fun e => e-1) (fun j => j+1) <;>
    simp only [mem_Ioc,mem_range] <;> intros <;> first | omega | (congr 1; omega)

private theorem divisor_polynomial (q : R) (N : ℕ) (hN : q^N=0) :
    (∑ d ∈ Ioc 0 N, ∑ e ∈ Ioc 0 N, (halfWeight d e : R)*q^(d*e)) =
    ∑ d ∈ Ioc 0 N, ∑ e ∈ Ioc 0 N, (rhsWeight e : R)*q^(d*e) := by
  let s := Ioc 0 N ×ˢ Ioc 0 N
  let deg := fun p : ℕ × ℕ => p.1*p.2
  have hmap (p : ℕ × ℕ) (hp : p ∈ s) : deg p ∈ Ioc 0 (N*N) := by
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    exact mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp hl).1 (mem_Ioc.mp hr).1,
      Nat.mul_le_mul (mem_Ioc.mp hl).2 (mem_Ioc.mp hr).2⟩
  rw [← sum_product',← sum_product']
  change (∑ p ∈ s, (halfWeight p.1 p.2 : R)*q^(deg p)) = ∑ p ∈ s, (rhsWeight p.2 : R)*q^(deg p)
  rw [← sum_fiberwise_of_maps_to hmap,← sum_fiberwise_of_maps_to hmap (fun p => (rhsWeight p.2 : R)*q^(deg p))]
  apply sum_congr rfl
  intro n hn
  have fib (w : ℕ × ℕ → ℤ) :
      (∑ p ∈ s.filter (fun p => deg p=n), (w p : R)*q^(deg p)) =
        ((∑ p ∈ s.filter (fun p => deg p=n), w p : ℤ):R)*q^n := by
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    exact fun p hp => by rw [(mem_filter.mp hp).2]
  rw [fib (fun p => halfWeight p.1 p.2),fib (fun p => rhsWeight p.2)]
  by_cases h : n ≤ N
  · have he := Nat.divisorsAntidiagonal_eq_prod_filter_of_le (Nat.ne_of_gt (mem_Ioc.mp hn).1) h
    change n.divisorsAntidiagonal = s.filter (fun p => deg p=n) at he
    rw [← he,divisor_boundary,Nat.sum_divisorsAntidiagonal' (fun _ e => rhsWeight e)]
    rfl
  · simp [pow_eq_zero_of_le (by omega : N ≤ n) hN]

private theorem nil_geom (x v : R) (N : ℕ) (hx : x^N=0) (hv : (1-x)*v=1) :
    (∑ j ∈ range N, x^j) = v ∧ (∑ j ∈ range N, (j:R)*x^j) = x*v^2 := by
  have h := mul_neg_geom_sum x N
  rw [hx,sub_zero] at h
  have hs : (∑ j ∈ range N, x^j) = v := by
    linear_combination v*h - (∑ j ∈ range N, x^j)*hv
  have shift : (∑ j ∈ range N, (j:R)*x^j) =
      ∑ j ∈ range N, ((j:R)+1)*x^(j+1) := by
    have ha := sum_range_succ (fun j => (j:R)*x^j) N
    rw [sum_range_succ',hx,mul_zero,add_zero] at ha
    simpa using ha.symm
  have hrel : (∑ j ∈ range N, ((j:R)+1)*x^(j+1)) =
      x*(∑ j ∈ range N, (j:R)*x^j)+x*v := by
    rw [← hs,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [pow_succ]; ring
  refine ⟨hs,?_⟩
  linear_combination v*(shift.trans hrel) - (∑ j ∈ range N, (j:R)*x^j)*hv

private theorem sum_pairs (f : ℕ → R) (N : ℕ) :
    (∑ e ∈ range (2*N), f e) = ∑ j ∈ range N, (f (2*j)+f (2*j+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=2*N+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]

private theorem sum_extend_nil (f : ℕ → R) {N M : ℕ} (h : N ≤ M)
    (hf : ∀ j, N ≤ j → f j=0) : ∑ j ∈ range N, f j = ∑ j ∈ range M, f j := by
  apply sum_subset_zero_on_sdiff (range_mono h) _ (fun _ _ => rfl)
  exact fun j hj => hf j (by simpa using (mem_sdiff.mp hj).2)


private theorem half_row (q : R) (d N : ℕ) (hd : 0<d) (hN : q^N=0)
    (v u : R) (hv : (1-(q^d)^2)*v=1) (hu : (1+q^d)*u=1) :
    (∑ e ∈ Ioc 0 N, (halfWeight d e : R)*q^(d*e)) =
      thetaW q d*(1+10*((q^d)^2*v)+8*((q^d)^2*v)^2+4*(q^d*u^2)) := by
  let x := q^d
  let y := x^2
  have hx : x^N=0 := by
    rw [show x^N=q^(d*N) from (pow_mul q d N).symm]
    exact pow_eq_zero_of_le (by nlinarith) hN
  have hy : y^N=0 := by
    rw [show y^N=x^(2*N) from (pow_mul x 2 N).symm]
    exact pow_eq_zero_of_le (by omega) hx
  obtain ⟨hg,hw⟩ := nil_geom y v N hy hv
  let f := fun e : ℕ => (halfWeight d e : R)*x^e
  have hsum : (∑ e ∈ Ioc 0 N, (halfWeight d e : R)*q^(d*e)) = ∑ e ∈ range (N+1), f e := by
    rw [sum_pos,sum_range_succ']
    simp [f,halfWeight,hd.ne',pow_mul,x]
  have hzero (e : ℕ) (he : e<d) : f e=0 := by simp [f,halfWeight,he.ne',Nat.not_lt.mpr he.le]
  rw [hsum,sum_extend_nil f (show N+1 ≤ d+(2*N+1) by omega)
    (fun j hj => by simp [f,pow_eq_zero_of_le (by omega : N≤j) hx]),sum_range_add,
    sum_eq_zero (fun e he => hzero e (mem_range.mp he)),zero_add,sum_range_succ',sum_pairs]
  let w := thetaW q d
  have wz : f (d+0)=w := by simp [f,w,thetaW,halfWeight,pow_mul,x]
  have term (j : ℕ) :
      f (d+(2*j+1)) + f (d+(2*j+1+1)) =
        w*((4*x+2*y)*y^j + 8*x*((j:R)*y^j)) := by
    have h₁ : d<d+(2*j+1) := by omega
    have h₂ : d<d+(2*j+1+1) := by omega
    have ho : d%2 ≠ (d+(2*j+1))%2 := by omega
    have he : d%2 = (d+(2*j+1+1))%2 := by omega
    simp only [f,halfWeight,if_pos h₁,if_pos h₂,if_neg ho,if_pos he]
    push_cast
    simp only [w,thetaW,pow_add,pow_mul,pow_one,y]
    change _ = (-1:R)^d * x^d * _
    ring
  rw [wz]
  simp_rw [term]
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,hg,hw]
  have hsub : u=(1-x)*v := by
    change (1-x^2)*v=1 at hv
    change (1+x)*u=1 at hu
    linear_combination -u*hv + (1-x)*v*hu
  change _ = w * (1+10*(y*v)+8*(y*v)^2+4*(x*u^2))
  rw [hsub]
  dsimp only [y] at *
  linear_combination w*(8*x^2-4*x)*v*hv

private theorem full_row (q : R) (d N : ℕ) (hd : 0<d) (hN : q^N=0)
    (v u : R) (hv : (1-(q^d)^2)*v=1) (hu : (1+q^d)*u=1) :
    (∑ e ∈ Ioc 0 N, (rhsWeight e : R)*q^(d*e)) =
      -4*((q^d)^2*v^2)-q^d*u := by
  let x := q^d
  let y := x^2
  have hx : x^N=0 := by
    rw [show x^N=q^(d*N) from (pow_mul q d N).symm]
    exact pow_eq_zero_of_le (by nlinarith) hN
  have hy : y^N=0 := by
    rw [show y^N=x^(2*N) from (pow_mul x 2 N).symm]
    exact pow_eq_zero_of_le (by omega) hx
  obtain ⟨hg,hw⟩ := nil_geom y v N hy hv
  let f := fun j : ℕ => (rhsWeight (j+1):R)*x^(j+1)
  rw [sum_pos]
  simp_rw [pow_mul q d]
  change (∑ j ∈ range N, f j) = _
  rw [sum_extend_nil f (show N≤2*N by omega) (fun j hj => by
    simp [f,pow_eq_zero_of_le (by omega : N ≤ j+1) hx]),sum_pairs]
  have term (j : ℕ) : f (2*j)+f (2*j+1)=(-x-3*y)*y^j-4*y*((j:R)*y^j) := by
    have ho : Odd (2*j+1) := ⟨j,rfl⟩
    have he : Even (2*j+1+1) := ⟨j+1,by omega⟩
    simp only [f,rhsWeight,ho.neg_one_pow,he.neg_one_pow,if_neg (Nat.not_even_iff_odd.mpr ho),if_pos he]
    push_cast
    simp only [pow_succ,pow_mul,y]
    ring
  simp_rw [term]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,hg,hw]
  change (-x-3*y)*v-4*y*(y*v^2) = -4*(y*v^2)-x*u
  have hsub : u=(1-x)*v := by
    change (1-x^2)*v=1 at hv
    change (1+x)*u=1 at hu
    linear_combination -u*hv + (1-x)*v*hu
  rw [hsub]
  dsimp only [y]
  linear_combination 4*x^2*v*hv


private def aTerm (q : R) (v : ℕ → R) (d : ℕ) := (q^d)^2*v (2*d)
private def bTerm (q : R) (u : ℕ → R) (d : ℕ) := q^d*(u d)^2
private def diagonalSum (q : R) (v : ℕ → R) (N : ℕ) :=
  ∑ d ∈ Ioc 0 N, (q^d)^2*(v (2*d))^2
private def altSum (q : R) (u : ℕ → R) (N : ℕ) := ∑ d ∈ Ioc 0 N, q^d*u d

private theorem divisor_series (q : R) (v u : ℕ → R)
    (hv : ∀ j, 0<j → (1-q^j)*v j=1) (hu : ∀ j, 0<j → (1+q^j)*u j=1)
    (N : ℕ) (hN : q^N=0) :
    (∑ d ∈ Ioc 0 N, thetaW q d*(1+10*aTerm q v d+8*(aTerm q v d)^2+4*bTerm q u d)) =
      -4*diagonalSum q v N-altSum q u N := by
  have even (d : ℕ) (hd : 0<d) : (1-(q^d)^2)*v (2*d) = 1 := by
    rw [← pow_mul,Nat.mul_comm d 2]
    exact hv _ (by omega)
  have h := divisor_polynomial q N hN
  have hl := sum_congr (s₁ := Ioc 0 N) rfl
    (fun d hd => half_row q d N (mem_Ioc.mp hd).1 hN _ _ (even d (mem_Ioc.mp hd).1) (hu d (mem_Ioc.mp hd).1))
  have hr := sum_congr (s₁ := Ioc 0 N) rfl
    (fun d hd => full_row q d N (mem_Ioc.mp hd).1 hN _ _ (even d (mem_Ioc.mp hd).1) (hu d (mem_Ioc.mp hd).1))
  rw [hl,hr,sum_sub_distrib,← mul_sum] at h
  exact h

private def stripIdentity (q : R) (v : ℕ → R) (N : ℕ) (C : R) :=
  let w := thetaW q
  let a := aTerm q v
  (oddP q N * allP q (-1) N)*C = -2*diagonalSum q v N -
    ∑ d ∈ Ioc 0 N, w d*(1+5*a d+4*(a d)^2-2*partialH q v d)

private theorem theta_from_strips (q C : R) (v u : ℕ → R)
    (hv : ∀ j, 0<j → (1-q^j)*v j=1) (hu : ∀ j, 0<j → (1+q^j)*u j=1)
    (N : ℕ) (hN : q^N=0) (hs : stripIdentity q v N C) :
    (oddP q N * allP q (-1) N)*(1+4*C-2*altSum q v N) =
      1+8*∑ d ∈ Ioc 0 N, thetaW q d*bTerm q u d := by
  obtain ⟨hθ,hd⟩ := differentiated_parameter q v u hv hu N hN
  apply count_theta_assembly _ _ _ _ _ _ _ _ _ _ _ hs _ (divisor_series q v u hv hu N hN)
  · rw [sum_range_succ',← sum_pos] at hθ
    simp only [thetaW,pow_zero,mul_zero,one_mul] at hθ
    unfold thetaW
    linear_combination hθ
  · rw [sum_range_succ'] at hd
    simp only [partialH,range_zero,sum_empty,mul_zero,add_zero] at hd
    simpa only [altSum,sum_pos,partialH] using hd


/-! Partition the strip sum by the difference and the sum of its positive indices. -/

private theorem square_offsets (F : ℕ → ℕ → R) (N : ℕ)
    (h : ∀ i j, i<N → N≤j → F i j + F j i=0) :
    (∑ i ∈ range N, ∑ j ∈ range N, F i j) =
    (∑ i ∈ range N, F i i) + ∑ d ∈ range N, ∑ i ∈ range N,
      (F i (i+d+1)+F (i+d+1) i) := by
  classical
  let B := fun i j => if i<j then F i j else 0
  let C := fun i j => if i<j then F j i else 0
  have decomp (i j : ℕ) : F i j = (if j=i then F i i else 0) + B i j + C j i := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp [B,C,hij,hij.ne',Nat.not_lt.mpr hij.le]
    · simp [B,C]
    · simp [B,C,hji,hji.ne,Nat.not_lt.mpr hji.le]
  conv_lhs => enter [2,i,2,j]; rw [decomp]
  conv_lhs => simp only [sum_add_distrib,sum_ite_eq']
  have hh : (∑ i ∈ range N, if i ∈ range N then F i i else 0) = ∑ i ∈ range N, F i i :=
    sum_congr rfl fun _ hi => if_pos hi
  rw [hh,sum_comm (f:=fun i j => C j i),add_assoc,← sum_add_distrib,sum_comm (f:=fun d i => F i (i+d+1)+F (i+d+1) i)]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib]
  let G := fun j => B i j + C i j
  change (∑ j ∈ range N, G j) = _
  have extN := sum_extend_nil G (show N ≤ i+1+N by omega) (fun j hj => by
    have hij : i<j := lt_of_lt_of_le (mem_range.mp hi) hj
    simpa [G,B,C,hij] using h i j (mem_range.mp hi) hj)
  rw [extN,sum_range_add,sum_eq_zero (fun j hj => by
    have hle : ¬ i<j := by have := mem_range.mp hj; omega
    simp [G,B,C,hle]),zero_add]
  apply sum_congr rfl
  intro j _
  simp [G,B,C,show i+1+j=i+j+1 by omega]

private def diffTerm (q : R) (v : ℕ → R) (i j : ℕ) :=
  thetaW q (Nat.dist (i+1) (j+1)) * (q^2)^(i+1) * v (2*(i+1)) * v (2*(j+1))

private theorem difference_strips (q : R) (v : ℕ → R)
    (hv : ∀ j, 0<j → (1-q^j)*v j=1) (N : ℕ) (hN : q^N=0) :
    (∑ i ∈ range N, ∑ j ∈ range N, diffTerm q v i j) =
      diagonalSum q v N + ∑ d ∈ Ioc 0 N, thetaW q d *
        ((1+(q^2)^d)*v (2*d))*partialH q v d := by
  let Q := q^2
  let r := fun j => v (2*j)
  have hr (j : ℕ) (hj : 0<j) : (1-Q^j)*r j=1 := by
    dsimp only [Q,r]; rw [← pow_mul]; exact hv _ (by omega)
  have rr (j : ℕ) (hj : N≤j) (hp : 0<j) : r j=1 := by
    have hh := hr j hp
    have hz : Q^j=0 := by dsimp only [Q]; rw [← pow_mul]; exact pow_eq_zero_of_le (by omega) hN
    simpa [hz] using hh
  have pair (i d : ℕ) :
      diffTerm q v i (i+d+1) + diffTerm q v (i+d+1) i =
        thetaW q (d+1)*((Q^(i+1)+Q^(i+1+(d+1)))*r (i+1)*r (i+1+(d+1))) := by
    have hh : Nat.dist (i+1) (i+d+1+1) = d+1 := by
      rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    unfold diffTerm
    rw [Nat.dist_comm (i+d+1+1),hh,show i+d+1+1=i+1+(d+1) by omega]
    dsimp [Q,r]; ring
  have vanish (i j : ℕ) (hi : i<N) (hj : N≤j) : diffTerm q v i j + diffTerm q v j i = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
    rw [show i+1+d=i+d+1 by omega,pair,thetaW]
    have hs : N≤(d+1)*(d+1)+2*(i+1) := by nlinarith
    have hz : q^((d+1)*(d+1)) * Q^(i+1) = 0 := by
      dsimp only [Q]; rw [← pow_mul,← pow_add]; exact pow_eq_zero_of_le hs hN
    rw [pow_add Q (i+1) (d+1)]
    linear_combination ((-1:R)^(d+1)*(1+Q^(d+1))*r (i+1)*r (i+1+(d+1)))*hz
  rw [square_offsets _ _ vanish]
  congr 1
  · rw [diagonalSum,sum_pos]
    apply sum_congr rfl
    intro i _
    simp only [diffTerm,Nat.dist_self,thetaW,zero_mul,pow_zero,one_mul]
    ring
  · rw [sum_pos]
    apply sum_congr rfl
    intro d _
    simp_rw [pair]
    rw [← mul_sum,mul_assoc]
    congr 1
    let D := d+1
    have sd (i : ℕ) : (Q^(i+1)+Q^(i+1+D))*r (i+1)*r (i+1+D) =
        ((1+Q^D)*r D)*(r (i+1)-r (i+1+D)) := by
      have hh := shifted_difference Q r hr (i+1) D (by omega)
      linear_combination r D * hh - ((Q^(i+1)+Q^(i+1+D))*r (i+1)*r (i+1+D))*hr D (by dsimp [D]; omega)
    change (∑ i ∈ range N, (Q^(i+1)+Q^(i+1+D))*r (i+1)*r (i+1+D)) = _
    simp_rw [sd]
    rw [← mul_sum]
    congr 1
    have tel := shifted_prefix (fun i => r (i+1)-1) N D
    have tail (i : ℕ) : r (N+i+1)-1=0 := by rw [rr _ (by omega) (by omega),sub_self]
    simp only [tail,sum_const_zero,sub_zero,sub_sub_sub_cancel_right] at tel
    have aj (i : ℕ) : r (i+1)-1=q^(2*(i+1))*v (2*(i+1)) := by
      have hh := hr (i+1) (by omega)
      dsimp [Q,r] at hh ⊢
      rw [← pow_mul] at hh
      linear_combination hh
    simp_rw [show ∀ i : ℕ, i+1+D=D+i+1 by omega]
    simpa only [aj,partialH] using tel


private def plusTerm (q : R) (v : ℕ → R) (i j : ℕ) :=
  thetaW q (i+j+2)*v (2*(i+1))*v (2*(j+1))

private theorem sum_strips (q : R) (v : ℕ → R)
    (hv : ∀ j, 0<j → (1-q^j)*v j=1) (N : ℕ) (hN : q^N=0) :
    (∑ i ∈ range N, ∑ j ∈ range N, plusTerm q v i j) =
      ∑ d ∈ Ioc 0 N, thetaW q d*v (2*d)*((d:R)-1+2*partialH q v (d-1)) := by
  let Q := q^2
  let r := fun j => v (2*j)
  let f := fun d : ℕ => thetaW q d*r d*((d:R)-1+2*partialH q v (d-1))
  have hr (j : ℕ) (hj : 0<j) : (1-Q^j)*r j=1 := by
    dsimp only [Q,r]; rw [← pow_mul]; exact hv _ (by omega)
  have w0 (d : ℕ) (hd : N≤d) : thetaW q d=0 := by
    simp [thetaW,pow_eq_zero_of_le (hd.trans (Nat.le_mul_self d)) hN]
  have toTri (i : ℕ) : (∑ j ∈ range N, plusTerm q v i j) = ∑ j ∈ range (N-i), plusTerm q v i j := by
    symm
    exact sum_extend_nil _ (by omega) fun j hj => by simp [plusTerm,w0 (i+j+2) (by omega)]
  simp_rw [toTri]
  rw [← sum_range_diag_flip]
  have coeff (l : ℕ) : (∑ i ∈ range (l+1), plusTerm q v i (l-i))=f (l+2) := by
    have term (i : ℕ) (hi : i∈range (l+1)) :
        plusTerm q v i (l-i) = thetaW q (l+2)*r (l+2)*(r (i+1)+r (l-i+1)-1) := by
      have hle := Nat.le_of_lt_succ (mem_range.mp hi)
      have h := fixed_sum Q r hr (i+1) (l-i+1) (by omega) (by omega)
      rw [show i+1+(l-i+1)=l+2 by omega] at h
      simp only [plusTerm,show i+(l-i)=l by omega]
      change thetaW q (l+2)*r (i+1)*r (l-i+1) = _
      linear_combination thetaW q (l+2)*(r (l+2)*h-r (i+1)*r (l-i+1)*hr (l+2) (by omega))
    rw [sum_congr rfl term,← mul_sum]
    unfold f
    congr 1
    have ref := sum_range_reflect (fun i => r (i+1)) (l+1)
    simp only [Nat.add_sub_cancel] at ref
    have ar (i : ℕ) : r (i+1)=1+q^(2*(i+1))*v (2*(i+1)) := by
      have h := hv (2*(i+1)) (by omega)
      dsimp only [r]; linear_combination h
    rw [sum_sub_distrib,sum_add_distrib,ref]
    simp only [ar,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
      partialH,show l+2-1=l+1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  simp_rw [coeff]
  rw [sum_pos]
  change (∑ i ∈ range N, f (i+2)) = ∑ i ∈ range N, f (i+1)
  have shift := sum_range_succ' (fun i => f (i+1)) N
  rw [sum_range_succ] at shift
  have hf1 : f 1=0 := by simp [f,partialH]
  have hfN : f (N+1)=0 := by simp [f,w0 (N+1) (by omega)]
  simpa only [hf1,hfN,add_zero] using shift.symm

private def centerTerm (q : R) (v : ℕ → R) (d : ℕ) :=
  thetaW q d * (2*(d:R)-1) * v (2*d)

private theorem collect_strips (q C : R) (v : ℕ → R)
    (hv : ∀ j, 0<j → (1-q^j)*v j=1) (N : ℕ) (hN : q^N=0)
    (hs : (oddP q N * allP q (-1) N)*C =
        -(∑ d ∈ Ioc 0 N, centerTerm q v d) -
        2*(∑ i ∈ range N, ∑ j ∈ range N, diffTerm q v i j) +
        2*(∑ i ∈ range N, ∑ j ∈ range N, plusTerm q v i j)) :
    stripIdentity q v N C := by
  unfold stripIdentity
  rw [hs,difference_strips q v hv N hN,sum_strips q v hv N hN]
  have collapse (d : ℕ) (hd : d∈Ioc 0 N) :
      -centerTerm q v d - 2*(thetaW q d*((1+(q^2)^d)*v (2*d))*partialH q v d) +
        2*(thetaW q d*v (2*d)*((d:R)-1+2*partialH q v (d-1))) =
      -(thetaW q d*(1+5*aTerm q v d+4*(aTerm q v d)^2-2*partialH q v d)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Ioc.mp hd).1)
    have h := hv (2*(k+1)) (by omega)
    let a := q^(2*(k+1))*v (2*(k+1))
    have hr : v (2*(k+1))=1+a := by dsimp [a]; linear_combination h
    have hh : partialH q v (k+1) = partialH q v k + a := sum_range_succ _ k
    simp only [centerTerm,aTerm,← pow_mul,Nat.mul_comm (k+1) 2,hh]
    change -(thetaW q (k+1)*(2*((k+1:ℕ):R)-1)*v (2*(k+1))) -
      2*(thetaW q (k+1)*((1+q^(2*(k+1)))*v (2*(k+1)))*(partialH q v k+a)) +
      2*(thetaW q (k+1)*v (2*(k+1))*(((k+1:ℕ):R)-1+2*partialH q v k)) = _
    rw [add_mul,one_mul]
    change _ = -(thetaW q (k+1)*(1+5*a+4*a^2-2*(partialH q v k+a)))
    rw [show q^(2*(k+1))*v (2*(k+1))=a from rfl]
    rw [hr]
    ring
  have hh := sum_congr rfl collapse
  simp only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← mul_sum] at hh
  linear_combination hh


/-! Translate the signed cone by the integer theta index before taking positive strips. -/

private def zsign (R : Type*) [CommRing R] (s : ℤ) : R := (s.negOnePow : ℤ)
private def bIndex (m k : ℕ) : ℤ := (k:ℤ)+1-m
private def zTheta (q : R) (s : ℤ) := zsign R s*q^((s^2).toNat)
private def coneBlock (q : R) (m : ℕ) :=
  ∑ k ∈ range (2*m-1), (-1:R)^k*q^(((m:ℤ)^2-(bIndex m k)^2).toNat)
private def shiftedBlock (q : R) (m : ℕ) (u : ℤ) :=
  ∑ k ∈ range (2*m-1), q^(((u+bIndex m k)^2+(m:ℤ)^2-(bIndex m k)^2).toNat)

private theorem symmetric_interval (F : ℤ → R) (N : ℕ) :
    (∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), F s) =
      F 0 + ∑ j ∈ range N, (F ((j:ℤ)+1)+F (-((j:ℤ)+1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : Icc (-((N:ℤ)+1)) ((N:ℤ)+1) =
        insert (-((N:ℤ)+1)) (insert ((N:ℤ)+1) (Icc (-(N:ℤ)) N)) := by
      ext x; simp only [mem_Icc,mem_insert]; omega
    rw [Nat.cast_succ,hs,sum_insert (by simp; omega),sum_insert (by simp),ih,sum_range_succ]
    ring

private theorem shift_block (q : R) (m N : ℕ) (hN : q^N=0) :
    (∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), zTheta q s)*coneBlock q m =
    ∑ u ∈ Icc (-(N:ℤ)) (N:ℤ), -(zsign R (u+m))*shiftedBlock q m u := by
  let S := Icc (-(N:ℤ)) (N:ℤ)
  unfold coneBlock shiftedBlock
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro k hk
  let b := bIndex m k
  have hk' := mem_range.mp hk
  have hb : -(m:ℤ)<b ∧ b < m := by dsimp [b,bIndex]; omega
  have he : (m:ℤ) ≤ (m:ℤ)^2-b^2 := by
    have h₁ := mul_nonneg (by omega : 0≤(m:ℤ)+b-1) (by omega : 0≤(m:ℤ)-b)
    have h₂ := mul_nonneg (by omega : 0≤(m:ℤ)-b-1) (by omega : 0≤(m:ℤ)+b)
    nlinarith
  let E := fun s : ℤ => (s^2+(m:ℤ)^2-b^2).toNat
  have bd (s : ℤ) : -(E s:ℤ) ≤ s-b ∧ s-b ≤ E s ∧ -(E s:ℤ) ≤ s ∧ s ≤ E s := by
    have bound (t : ℤ) : t ≤ t^2 := by
      by_cases hh : 1≤t
      · nlinarith [mul_nonneg (by omega : 0≤t-1) (by omega : 0≤t)]
      · have ht : t≤0 := by omega
        exact ht.trans (sq_nonneg _)
    have h₁ := bound s
    have h₂ : -s ≤ s^2 := by simpa using bound (-s)
    dsimp [E]; omega
  have sign (u : ℤ) : zsign R (u+b)*(-1:R)^k = -(zsign R (u+m)) := by
    rw [← Int.cast_negOnePow_natCast R k]
    unfold zsign
    rw [← Int.cast_mul,← Units.val_mul,← Int.negOnePow_add]
    have heq : (u+b+(k:ℤ)).negOnePow = -(u+m).negOnePow := by
      rw [← Int.negOnePow_succ,Int.negOnePow_eq_iff]
      exact ⟨(k:ℤ)-m,by dsimp [b,bIndex]; ring⟩
    simp [heq]
  have val (s : ℤ) : zTheta q s*((-1:R)^k*q^(((m:ℤ)^2-b^2).toNat)) =
      -(zsign R ((s-b)+m))*q^(E s) := by
    have hex : E s = (s^2).toNat+((m:ℤ)^2-b^2).toNat := by
      dsimp [E]; rw [show s^2+(m:ℤ)^2-b^2=s^2+((m:ℤ)^2-b^2) by ring,
        Int.toNat_add (sq_nonneg _) (by omega)]
    have hs := sign (s-b)
    rw [sub_add_cancel] at hs
    rw [hex,pow_add,zTheta]
    linear_combination q^((s^2).toNat)*q^(((m:ℤ)^2-b^2).toNat)*hs
  rw [sum_mul]
  refine sum_bij_ne_zero (fun s _ _ => s-b) ?_ ?_ ?_ ?_
  · intro s _ h
    have hh := bd s
    change zTheta q s*((-1:R)^k*q^(((m:ℤ)^2-b^2).toNat)) ≠ 0 at h
    rw [val] at h
    have hlt : E s < N := by
      by_contra! hge
      exact h (by rw [pow_eq_zero_of_le hge hN,mul_zero])
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intros; omega
  · intro u _ hu
    change -(zsign R (u+m))*q^(E (u+b)) ≠ 0 at hu
    have hh := bd (u+b)
    have hlt : E (u+b) < N := by
      by_contra! hge
      exact hu (by rw [pow_eq_zero_of_le hge hN,mul_zero])
    refine ⟨u+b,mem_Icc.mpr ⟨by omega,by omega⟩,?_,by omega⟩
    change zTheta q (u+b)*((-1:R)^k*q^(((m:ℤ)^2-b^2).toNat)) ≠ 0
    simpa only [val,add_sub_cancel_right] using hu
  · intro s _ _
    change _ = -(zsign R ((s-b)+m))*q^(E (s-b+b))
    rw [sub_add_cancel]; exact val s

private theorem reflect_block (q : R) (m : ℕ) (u : ℤ) :
    shiftedBlock q m (-u) = shiftedBlock q m u := by
  unfold shiftedBlock
  rw [← sum_range_reflect _ (2*m-1)]
  apply sum_congr rfl
  intro k hk
  have hh := mem_range.mp hk
  have hb : bIndex m (2*m-1-1-k) = -bIndex m k := by dsimp [bIndex]; omega
  rw [hb]
  congr 2
  ring

private theorem block_positive (q : R) (m u : ℕ) (hm : 0 < m) (v : R)
    (hv : (1-q^(2*u))*v=1) :
    shiftedBlock q m u =
      (q^((((u:ℤ)-m)^2).toNat+2*u)-q^((u+m)^2))*v := by
  have h := cone_strip q m u hm
  dsimp only at h
  have term (k : ℕ) : (((u:ℤ)+bIndex m k)^2+(m:ℤ)^2-(bIndex m k)^2).toNat =
      (((u:ℤ)-m)^2).toNat+2*u+2*u*k := by
    have he := offset_degree (m:ℤ) (u:ℤ) (k:ℤ)
    change _ = ((u:ℤ)-m)^2+2*u+2*u*k at he
    rw [show ((u:ℤ)+bIndex m k)^2+(m:ℤ)^2-(bIndex m k)^2 = _ from he]
    rw [Int.toNat_add (by positivity) (by positivity),Int.toNat_add (sq_nonneg _) (by positivity)]
    simp (disch := positivity) [Int.toNat_mul]
  simp_rw [shiftedBlock,term]
  linear_combination v*h - (∑ k ∈ range (2*m-1), q^((((u:ℤ)-m)^2).toNat+2*u+2*u*k))*hv


private theorem theta_interval (q : R) (v u : ℕ → R)
    (hv : ∀ j, 0<j → (1-q^j)*v j=1) (hu : ∀ j, 0<j → (1+q^j)*u j=1)
    (N : ℕ) (hN : q^N=0) : oddP q N*allP q (-1) N =
      ∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), zTheta q s := by
  have h := (differentiated_parameter q v u hv hu N hN).1
  have zp (j : ℕ) : zTheta q (j:ℤ) = thetaW q j := by
    simp (disch := positivity) [zTheta,zsign,thetaW,sq,Int.toNat_mul]
  have zn (s : ℤ) : zTheta q (-s)=zTheta q s := by simp [zTheta,zsign]
  rw [symmetric_interval]
  simp_rw [zn,← Nat.cast_succ, zp, ← two_mul]
  rw [← mul_sum]
  rw [sum_range_succ'] at h
  have z0 : zTheta q 0 = 1 := by simp [zTheta,zsign]
  have w0 : thetaW q 0 = 1 := by simp [thetaW]
  rw [w0] at h
  rw [z0]
  linear_combination h

private theorem sign_dist (u m : ℕ) :
    ((-1:R)^(u+m) = (-1:R)^(Nat.dist u m)) ∧
      (((u:ℤ)-m)^2).toNat = Nat.dist u m*Nat.dist u m := by
  rcases le_total u m with hl|hl
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.dist_eq_sub_of_le (by omega),Nat.add_sub_cancel_left,
      show u+(u+k)=2*u+k by omega,pow_add,pow_mul]
    simp (disch := positivity) [sq,Int.toNat_mul]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.dist_eq_sub_of_le_right (by omega),Nat.add_sub_cancel_left,
      show m+k+m=2*m+k by omega,pow_add,pow_mul]
    simp (disch := positivity) [sq,Int.toNat_mul]

private def naturalCone (q : R) (v : ℕ → R) (N : ℕ) :=
  ∑ i ∈ range N, coneBlock q (i+1)*v (2*(i+1))

private theorem cone_to_strips (q : R) (v u : ℕ → R)
    (hv : ∀ j, 0<j → (1-q^j)*v j=1) (hu : ∀ j, 0<j → (1+q^j)*u j=1)
    (N : ℕ) (hN : q^N=0) : stripIdentity q v N (naturalCone q v N) := by
  apply collect_strips q _ v hv N hN
  rw [theta_interval q v u hv hu N hN,naturalCone,mul_sum,sum_pos]
  let T := ∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), zTheta q s
  have row (l : ℕ) :
      T*(coneBlock q (l+1)*v (2*(l+1))) =
      -centerTerm q v (l+1) - 2*(∑ i ∈ range N, diffTerm q v i l) +
        2*(∑ i ∈ range N, plusTerm q v i l) := by
    let m := l+1
    have center : -(zsign R (0+(m:ℤ)))*shiftedBlock q m 0 * v (2*m) =
        -centerTerm q v m := by
      have deg (k : ℕ) : ((0+bIndex m k)^2+(m:ℤ)^2-(bIndex m k)^2).toNat = m*m := by
        rw [show (0+bIndex m k)^2+(m:ℤ)^2-(bIndex m k)^2=(m:ℤ)*(m:ℤ) by ring]
        simp (disch := positivity) [Int.toNat_mul]
      unfold shiftedBlock
      simp_rw [deg]
      simp only [sum_const,card_range,nsmul_eq_mul,zero_add,zsign,
        Int.cast_negOnePow_natCast,centerTerm,thetaW]
      rw [Nat.cast_sub (by dsimp [m]; omega)]
      push_cast
      ring
    let f := fun t : ℤ => -(zsign R (t+m))*shiftedBlock q m t
    have refl (t : ℤ) : f (-t) = f t := by
      dsimp [f]
      rw [reflect_block]
      have hs : (-t+(m:ℤ)).negOnePow=(t+m).negOnePow := by
        rw [Int.negOnePow_eq_iff]; exact ⟨-t,by ring⟩
      simp only [zsign,hs]
    have pos (i : ℕ) : f ((i:ℤ)+1)*v (2*m) = -diffTerm q v i l + plusTerm q v i l := by
      let j := i+1
      have sign : zsign R ((j:ℤ)+m) = (-1:R)^(j+m) := by
        rw [← Nat.cast_add]; exact Int.cast_negOnePow_natCast R _
      have hs := sign_dist (R:=R) j m
      change -(zsign R ((j:ℤ)+m))*shiftedBlock q m j * v (2*m) = _
      rw [sign,block_positive q m j (by dsimp [m]; omega) _ (hv (2*j) (by dsimp [j]; omega)),
        hs.2,pow_add q, pow_mul q 2 j]
      change _ = -(thetaW q (Nat.dist j m)*(q^2)^j*v (2*j)*v (2*m)) +
        thetaW q (i+l+2)*v (2*j)*v (2*m)
      rw [show i+l+2=j+m by dsimp [j,m]; omega]
      unfold thetaW
      rw [← hs.1,sq (j+m)]
      ring
    change T*(coneBlock q m*v (2*m)) = _
    rw [← mul_assoc,show T*coneBlock q m=∑ t ∈ Icc (-(N:ℤ)) (N:ℤ), f t from shift_block q m N hN,
      symmetric_interval,add_mul,sum_mul,center]
    have terms (i : ℕ) : (f ((i:ℤ)+1)+f (-((i:ℤ)+1)))*v (2*m) =
        -(2*diffTerm q v i l)+2*plusTerm q v i l := by
      rw [refl,add_mul,pos]; ring
    simp_rw [terms]
    rw [sum_add_distrib,sum_neg_distrib,← mul_sum,← mul_sum]
    ring
  change (∑ i ∈ range N, T*(coneBlock q (i+1)*v (2*(i+1)))) = _
  simp_rw [row]
  rw [sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← mul_sum,← mul_sum,
    sum_comm (f:=fun l i => diffTerm q v i l),sum_comm (f:=fun l i => plusTerm q v i l)]


private def kernelTerm (q a b : R) (n : ℕ) (s : Finset ℕ) : R :=
  (∏ i ∈ s, a*q^i) * (∏ j ∈ range s.card, (1-b*q^j)) *
    ∏ j ∈ Ico s.card n, (1+a*b*q^j)

/-- Finite polynomial form of the terminating q-Chu sum used by the rank transformation.
The subset weight collects the Gaussian coefficient times q to the staircase size. -/
private theorem finite_rank_kernel (q a b : R) (n : ℕ) :
    ∑ s ∈ (range n).powerset, kernelTerm q a b n s =
      ∏ i ∈ range n, (1+a*q^i) := by
  induction n generalizing b with
  | zero => simp [kernelTerm]
  | succ n ih =>
    rw [range_add_one, sum_powerset_insert (notMem_range_self (n := n))]
    have omitted (s : Finset ℕ) (hs : s ∈ (range n).powerset) :
        kernelTerm q a b (n+1) s = (1+a*b*q^n) * kernelTerm q a b n s := by
      have hc : s.card ≤ n := by simpa using card_le_card (mem_powerset.mp hs)
      unfold kernelTerm
      rw [prod_Ico_succ_top hc]
      ring
    have included (s : Finset ℕ) (hs : s ∈ (range n).powerset) :
        kernelTerm q a b (n+1) (insert n s) = a*q^n*(1-b) * kernelTerm q a (b*q) n s := by
      have hn : n ∉ s := fun h => (notMem_range_self (n := n)) (mem_powerset.mp hs h)
      unfold kernelTerm
      rw [prod_insert hn, card_insert_of_notMem hn, prod_range_succ', ← prod_Ico_add']
      simp_rw [pow_succ]
      simp only [pow_zero, mul_one]
      have p : (∏ x ∈ range s.card, (1-b*(q^x*q))) = ∏ x ∈ range s.card, (1-b*q*q^x) := by
        apply prod_congr rfl
        intros
        ring
      have t : (∏ x ∈ Ico s.card n, (1+a*b*(q^x*q))) = ∏ x ∈ Ico s.card n, (1+a*(b*q)*q^x) := by
        apply prod_congr rfl
        intros
        ring
      rw [p,t]
      ring
    rw [sum_congr rfl omitted, sum_congr rfl included, ← mul_sum, ← mul_sum, ih, ih,
      prod_insert (notMem_range_self (n := n))]
    ring

private def signedStair (q : K) : ℕ → K
  | 0 => 1
  | k+1 => -(q^k) * signedStair q k

private def baileyWeight (p : ℕ → K) (n k : ℕ) : K :=
  if k ≤ n then p (n-k) * p (n+k) else 0

private theorem weight_slide (q : K) (p : ℕ → K)
    (hp : ∀ i, (1-q^(i+1))*p (i+1) = p i) (n k : ℕ) (hk : k ≤ n) :
    (1-q^(n+(k+1)))*baileyWeight p n (k+1) =
      (1-q^(n-k))*baileyWeight p n k := by
  by_cases h : k = n
  · subst k
    simp [baileyWeight]
  · have hkn : k+1 ≤ n := by omega
    simp only [baileyWeight, hk, hkn, if_true]
    have htail := hp (n-(k+1))
    rw [show n-(k+1)+1 = n-k by omega] at htail
    calc
      _ = p (n-(k+1)) * ((1-q^(n+k+1))*p (n+k+1)) := by
        rw [Nat.add_assoc]; ring
      _ = _ := by rw [hp, ← htail]; ring

private theorem weight_prev (q : K) (p : ℕ → K)
    (hp : ∀ i, (1-q^(i+1))*p (i+1) = p i) (n k : ℕ) (hk : k ≤ n+1) :
    (1-q^(n+1-k))*(1-q^(n+1+k))*baileyWeight p (n+1) k = baileyWeight p n k := by
  by_cases h : k ≤ n
  · simp only [baileyWeight, hk, h, if_true]
    rw [show n+1-k=n-k+1 by omega, show n+1+k=n+k+1 by omega]
    calc
      _ = ((1-q^(n-k+1))*p (n-k+1)) * ((1-q^(n+k+1))*p (n+k+1)) := by ring
      _ = _ := by rw [hp, hp]
  · have he : k=n+1 := by omega
    subst k
    simp [baileyWeight]

private theorem stair_sum (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0) (p : ℕ → K)
    (hp : ∀ i, (1-q^(i+1))*p (i+1) = p i) (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ range (n+1), signedStair q k*(1+q^k)*baileyWeight p n k = baileyWeight p n 0 := by
  let t (k : ℕ) := signedStair q k * ((1-q^(n+k))*baileyWeight p n k)
  have step (k : ℕ) (hk : k ∈ range (n+1)) :
      (1-q^n)*(signedStair q k*(1+q^k)*baileyWeight p n k) = t k-t (k+1) := by
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    dsimp only [t, signedStair]
    rw [weight_slide q p hp n k hkn, pow_add]
    have hpow : q^k*q^(n-k)=q^n := by rw [← pow_add, Nat.add_sub_of_le hkn]
    linear_combination signedStair q k * baileyWeight p n k * hpow
  apply mul_left_cancel₀ (hq n hn)
  rw [mul_sum, sum_congr rfl step]
  have telesc : ∀ M, ∑ k ∈ range M, (t k-t (k+1)) = t 0 - t M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ,ih]; ring
  rw [telesc]
  simp [t, signedStair, baileyWeight]

private def pairAlpha (q : K) (k : ℕ) : K :=
  if k=0 then 1 else 4 * signedStair q k * q^k / (1+q^k)

private theorem pair_step (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0)
    (hu : ∀ n : ℕ, 0 < n → 1+q^n ≠ 0) (p : ℕ → K)
    (hp : ∀ i, (1-q^(i+1))*p (i+1) = p i) (n : ℕ) :
    (1+q^(n+1))^2 * (∑ k ∈ range (n+2), pairAlpha q k * baileyWeight p (n+1) k) =
      ∑ k ∈ range (n+1), pairAlpha q k * baileyWeight p n k := by
  let N := n+1
  have term (k : ℕ) (hk : k ∈ range (N+1)) :
      (1+q^N)^2 * (pairAlpha q k * baileyWeight p N k) - pairAlpha q k * baileyWeight p n k =
        4*q^N*(signedStair q k*(1+q^k)*baileyWeight p N k -
          if k=0 then baileyWeight p N 0 else 0) := by
    have hkn : k ≤ N := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [← weight_prev q p hp n k hkn]
    change (1+q^N)^2 * _ - pairAlpha q k * ((1-q^(N-k))*(1-q^(N+k))*_) = _
    by_cases h : k=0
    · subst k
      simp only [N, pairAlpha, ↓reduceIte, Nat.sub_zero, Nat.add_zero, signedStair, pow_zero]
      ring
    · have hk0 : 0 < k := by omega
      simp only [pairAlpha, if_neg h, sub_zero, pow_add]
      have ht : q^(N-k)*q^k = q^N := by rw [← pow_add, Nat.sub_add_cancel hkn]
      have hz := hu k hk0
      rw [← ht]
      field_simp
      ring
  have reduced := Finset.sum_congr rfl term
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, stair_sum q hq p hp N (by dsimp [N]; omega)] at reduced
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, if_true, sub_self, mul_zero] at reduced
  have he := sub_eq_zero.mp reduced
  rw [he, sum_range_succ]
  simp [N, baileyWeight]

private def invMinus (q : K) : ℕ → K
  | 0 => 1
  | k+1 => invMinus q k / (1-q^(k+1))

private def invPlus (q : K) : ℕ → K
  | 0 => 1
  | k+1 => invPlus q k / (1+q^(k+1))

private theorem finite_rank_pair (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0)
    (hu : ∀ n : ℕ, 0 < n → 1+q^n ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n+1), pairAlpha q k * baileyWeight (invMinus q) n k = (invPlus q n)^2 := by
  induction n with
  | zero => simp [pairAlpha, baileyWeight, invPlus, invMinus]
  | succ n ih =>
    have hp (j : ℕ) : (1-q^(j+1))*invMinus q (j+1) = invMinus q j := by
      rw [invMinus]
      field_simp [hq (j+1) (by omega)]
    have h := pair_step q hq hu (invMinus q) hp n
    rw [ih] at h
    rw [invPlus, div_pow, eq_div_iff (pow_ne_zero _ (hu (n+1) (by omega))), mul_comm]
    exact h

private def minusProd (q : K) : ℕ → K
  | 0 => 1
  | n+1 => minusProd q n * (1-q^(n+1))

private def positiveStair (q : K) : ℕ → K
  | 0 => 1
  | k+1 => q^k * positiveStair q k

private def gaussianWeight (q : K) (N k : ℕ) : K :=
  if k ≤ N then positiveStair q k * invMinus q k * invMinus q (N-k) * minusProd q N else 0

private theorem invMinus_step (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0) (j : ℕ) :
    (1-q^(j+1))*invMinus q (j+1) = invMinus q j := by
  rw [invMinus]
  field_simp [hq (j+1) (by omega)]

private theorem minusProd_cancel (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0) (n : ℕ) :
    invMinus q n * minusProd q n = 1 := by
  induction n with
  | zero => simp [invMinus, minusProd]
  | succ n ih =>
    rw [minusProd]
    calc
      _ = ((1-q^(n+1))*invMinus q (n+1)) * minusProd q n := by ring
      _ = _ := by rw [invMinus_step q hq, ih]

private theorem gaussian_succ (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0)
    (N k : ℕ) (hk : k ≤ N) :
    gaussianWeight q (N+1) (k+1) = gaussianWeight q N (k+1) + q^N * gaussianWeight q N k := by
  have prev : gaussianWeight q N (k+1) =
      positiveStair q (k+1) * invMinus q (k+1) * ((1-q^(N-k))*invMinus q (N-k)) * minusProd q N := by
    by_cases he : k=N
    · subst k; simp [gaussianWeight]
    · have hkn : k+1 ≤ N := by omega
      have h := invMinus_step q hq (N-(k+1))
      rw [show N-(k+1)+1 = N-k by omega] at h
      simp only [gaussianWeight, hkn, ite_true, h]
  rw [prev]
  simp only [gaussianWeight, hk, Nat.succ_le_succ hk, if_true, Nat.add_sub_add_right,
    positiveStair, minusProd]
  have he : q^k*q^(N-k) = q^N := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [← invMinus_step q hq k, pow_succ q N]
  linear_combination (positiveStair q k*invMinus q (k+1)*invMinus q (N-k)*minusProd q N)*he

private theorem subsets_weight (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0) (N k : ℕ) :
    (∑ s ∈ (range N).powersetCard k, ∏ i ∈ s, q^i) = gaussianWeight q N k := by
  classical
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp [gaussianWeight,positiveStair,invMinus,minusProd]
    | succ k =>
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp [gaussianWeight]
  | succ N ih =>
    cases k with
    | zero => simp [gaussianWeight, positiveStair, show invMinus q 0 = 1 from rfl, minusProd_cancel q hq]
    | succ k =>
      by_cases hk : k ≤ N
      · rw [gaussian_succ q hq N k hk, ← ih (k+1), ← ih k, range_add_one,
          powersetCard_succ_insert notMem_range_self, sum_union]
        · congr 1
          rw [sum_image, mul_sum]
          · refine sum_congr rfl fun s hs => ?_
            apply prod_insert
            exact fun h => notMem_range_self ((mem_powersetCard.mp hs).1 h)
          · intro s hs t ht heq
            have hsn : N ∉ s := fun h => notMem_range_self ((mem_powersetCard.mp hs).1 h)
            have htn : N ∉ t := fun h => notMem_range_self ((mem_powersetCard.mp ht).1 h)
            simpa [hsn,htn] using congrArg (fun a : Finset ℕ => a.erase N) heq
        · apply disjoint_left.mpr
          intro s hs hi
          obtain ⟨t,_,rfl⟩ := mem_image.mp hi
          exact notMem_range_self ((mem_powersetCard.mp hs).1 (mem_insert_self _ _))
      · have hcard : (range (N+1)).card < k+1 := by simp; omega
        simp [powersetCard_eq_empty.mpr hcard, gaussianWeight, show ¬ k+1 ≤ N+1 by omega]

private theorem finite_q_chu (q a b : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0) (n : ℕ) :
    (∑ k ∈ range (n+1), (gaussianWeight q n k * a^k) *
      (∏ j ∈ range k, (1-b*q^j)) * ∏ j ∈ Ico k n, (1+a*b*q^j)) =
      ∏ i ∈ range n, (1+a*q^i) := by
  rw [← finite_rank_kernel q a b]
  have hmap (s : Finset ℕ) (hs : s ∈ (range n).powerset) : s.card ∈ range (n+1) := by
    have hc := card_le_card (mem_powerset.mp hs)
    simp only [card_range] at hc
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmap (kernelTerm q a b n)]
  refine sum_congr rfl fun k _ => ?_
  rw [← powersetCard_eq_filter, ← subsets_weight q hq n k, sum_mul, sum_mul, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [kernelTerm, prod_mul_distrib, prod_const, (mem_powersetCard.mp hs).2]
  ring

private theorem finite_q_binomial (q a : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n+1), gaussianWeight q n k * a^k = ∏ i ∈ range n, (1+a*q^i) := by
  simpa using finite_q_chu q a 0 hq n

private theorem finite_conjugate_kernel (q : K)
    (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0) (r M : ℕ) :
    (∑ k ∈ range (M+1), (gaussianWeight q M k * (q^(r+1))^k) *
      (∏ j ∈ range k, (1+q^(r+j))) * ∏ j ∈ Ico k M, (1-q^(r+1+r+j))) =
      ∏ j ∈ range M, (1+q^(r+1+j)) := by
  simpa only [pow_add, neg_mul, mul_neg, sub_eq_add_neg, neg_neg, mul_assoc]
    using finite_q_chu q (q^(r+1)) (-(q^r)) hq M


private def rankNumerator (q : K) : ℕ → K
  | 0 => 1
  | j+1 => rankNumerator q j * (q^(j+1)*(1+q^j))

private theorem numerator_shift (q : K) (r k : ℕ) :
    rankNumerator q (r+k) = rankNumerator q r * (q^(r+1))^k * positiveStair q k *
      ∏ j ∈ range k, (1+q^(r+j)) := by
  induction k with
  | zero => simp [positiveStair]
  | succ k ih =>
    rw [← Nat.add_assoc, rankNumerator, ih, positiveStair, prod_range_succ, pow_succ (q^(r+1))]
    rw [show r+k+1=r+1+k by omega, pow_add q (r+1) k]
    ring

private theorem invMinus_tail (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0) (a k M : ℕ) (hk : k ≤ M) :
    invMinus q (a+M) * (∏ j ∈ Ico k M, (1-q^(a+1+j))) = invMinus q (a+k) := by
  induction M, hk using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    rw [prod_Ico_succ_top h]
    have he := invMinus_step q hq (a+M)
    rw [show a+1+M=a+M+1 by omega, ← Nat.add_assoc]
    calc
      _ = ((1-q^(a+M+1))*invMinus q (a+M+1)) * (∏ j ∈ Ico k M, (1-q^(a+1+j))) := by ring
      _ = _ := by rw [he,ih]

private theorem rank_convolution (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0) (r M : ℕ) :
    (∑ k ∈ range (M+1), rankNumerator q (r+k) * invMinus q (M-k) * invMinus q k *
      invMinus q (r+r+k)) = rankNumerator q r * invMinus q M * invMinus q (r+r+M) *
      ∏ j ∈ range M, (1+q^(r+1+j)) := by
  rw [← finite_conjugate_kernel q hq, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [gaussianWeight, if_pos hkn, numerator_shift q r k]
  have htail := invMinus_tail q hq (r+r) k M hkn
  simp only [show r+1+r=r+r+1 by omega]
  rw [← htail]
  linear_combination -(rankNumerator q r * invMinus q (r+r+M) * positiveStair q k *
    invMinus q k * invMinus q (M-k) * (q^(r+1))^k * (∏ j ∈ range k, (1+q^(r+j))) *
    (∏ j ∈ Ico k M, (1-q^(r+r+1+j)))) * minusProd_cancel q hq M


private theorem rank_sum_shift (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0) (N r : ℕ) (hr : r ≤ N) :
    (∑ j ∈ range (N+1), rankNumerator q j * invMinus q (N-j) * baileyWeight (invMinus q) j r) =
      rankNumerator q r * baileyWeight (invMinus q) N r *
        ∏ j ∈ range (N-r), (1+q^(r+1+j)) := by
  rw [show N+1=r+(N-r+1) by omega, sum_range_add]
  have hz : (∑ j ∈ range r, rankNumerator q j * invMinus q (N-j) * baileyWeight (invMinus q) j r) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [baileyWeight, not_le.mpr (mem_range.mp hj)]
  rw [hz, zero_add]
  have h := rank_convolution q hq r (N-r)
  simp only [baileyWeight, hr, ite_true, Nat.le_add_right, Nat.add_sub_cancel_left]
  rw [show N+r=r+r+(N-r) by omega]
  calc
    _ = ∑ k ∈ range (N-r+1), rankNumerator q (r+k) * invMinus q (N-r-k) * invMinus q k *
          invMinus q (r+r+k) := by
      apply sum_congr rfl
      intro k hk
      rw [show N-(r+k) = N-r-k by omega, show r+k+r = r+r+k by omega]
      ring
    _ = _ := by rw [h]; ring

private theorem invPlus_tail (q : K) (hu : ∀ n : ℕ, 0 < n → 1+q^n ≠ 0) (r M : ℕ) :
    invPlus q (r+M) * (∏ j ∈ range M, (1+q^(r+1+j))) = invPlus q r := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [prod_range_succ, ← Nat.add_assoc, invPlus, show r+1+M=r+M+1 by omega, ← ih]
    field_simp [hu (r+M+1) (by omega)]

/-- Finite rank transform. Multiplication by the square of the finite minus product
makes the limit on the right coefficientwise constant in its two factorial weights. -/
private theorem finite_rank_transform (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0)
    (hu : ∀ n : ℕ, 0 < n → 1+q^n ≠ 0) (N : ℕ) :
    invPlus q N * (∑ j ∈ range (N+1), rankNumerator q j * invMinus q (N-j) * (invPlus q j)^2) =
      ∑ r ∈ range (N+1), pairAlpha q r * rankNumerator q r * invPlus q r *
        baileyWeight (invMinus q) N r := by
  have hrow (j : ℕ) (hj : j ∈ range (N+1)) :
      (invPlus q j)^2 = ∑ r ∈ range (N+1), pairAlpha q r * baileyWeight (invMinus q) j r := by
    rw [← finite_rank_pair q hq hu j]
    apply sum_subset (range_mono (by have := mem_range.mp hj; omega))
    intro k _ hk
    simp only [mem_range] at hk
    simp [baileyWeight, show ¬ k ≤ j by omega]
  have hdouble : (∑ j ∈ range (N+1), rankNumerator q j * invMinus q (N-j) * (invPlus q j)^2) =
      ∑ r ∈ range (N+1), pairAlpha q r * ∑ j ∈ range (N+1),
        rankNumerator q j * invMinus q (N-j) * baileyWeight (invMinus q) j r := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [hrow j hj, mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    ring
  rw [hdouble, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hrN := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [rank_sum_shift q hq N r hrN]
  have htail := invPlus_tail q hu r (N-r)
  rw [show r+(N-r)=N by omega] at htail
  rw [← htail]
  ring


private theorem triangular_succ (n : ℕ) :
    (n+1)*(n+1+1)/2 = n*(n+1)/2+(n+1) := by
  rw [show (n+1)*(n+1+1)=n*(n+1)+(n+1)*2 by ring, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

private theorem signedStair_high (q : K) (n : ℕ) :
    signedStair q n * q^n = (-1)^n * q^(n*(n+1)/2) := by
  induction n with
  | zero => simp [signedStair]
  | succ n ih =>
    rw [signedStair, triangular_succ, pow_add, pow_succ (-1 : K)]
    linear_combination -(q^(n+1)) * ih

private theorem numerator_norm (q : K) (hu : ∀ n : ℕ, 0 < n → 1+q^n ≠ 0) (n : ℕ) :
    rankNumerator q n * invPlus q n * (1+q^n) = 2*q^(n*(n+1)/2) := by
  induction n with
  | zero => simp [rankNumerator, invPlus]; ring
  | succ n ih =>
    rw [rankNumerator, invPlus, triangular_succ, pow_add]
    have h : invPlus q n / (1+q^(n+1)) * (1+q^(n+1)) = invPlus q n :=
      div_mul_cancel₀ _ (hu _ (by omega))
    calc
      _ = q^(n+1) * rankNumerator q n * (1+q^n) *
          (invPlus q n / (1+q^(n+1)) * (1+q^(n+1))) := by ring
      _ = _ := by rw [h]; linear_combination q^(n+1) * ih

private theorem rank_weighted (q : K) (hu : ∀ n : ℕ, 0 < n → 1+q^n ≠ 0) (j : ℕ) :
    rankNumerator q j * (invPlus q j)^2 =
      if j=0 then 1 else 2*q^(j*(j+1)/2)*invPlus q j/(1+q^j) := by
  by_cases hj : j=0
  · subst j; simp [rankNumerator,invPlus]
  · rw [if_neg hj, eq_div_iff (hu _ (by omega))]
    linear_combination invPlus q j * numerator_norm q hu j

private theorem rank_lambert (q : K) (hu : ∀ n : ℕ, 0 < n → 1+q^n ≠ 0) (r : ℕ) :
    pairAlpha q r * rankNumerator q r * invPlus q r =
      if r=0 then 1 else 8*(-1)^r*q^(r*(r+1))/(1+q^r)^2 := by
  by_cases hr : r=0
  · subst r; simp [pairAlpha,rankNumerator,invPlus]
  · rw [if_neg hr, pairAlpha, if_neg hr]
    have hu' := hu r (by omega)
    have ht : r*(r+1)/2+r*(r+1)/2 = r*(r+1) := by
      have h : 2 ∣ r*(r+1) := even_iff_two_dvd.mp (by
        rcases Nat.even_or_odd r with he|ho
        · exact he.mul_right _
        · exact Even.mul_left (by obtain ⟨j,hj⟩ := ho; exact ⟨j+1, by omega⟩ : Even (r+1)) _)
      omega
    rw [← ht, pow_add]
    field_simp
    linear_combination 4 * rankNumerator q r * invPlus q r * (1+q^r) * signedStair_high q r +
      4 * ((-1)^r*q^(r*(r+1)/2)) * numerator_norm q hu r

private theorem finite_lambert_transform (q : K) (hq : ∀ n : ℕ, 0 < n → 1-q^n ≠ 0)
    (hu : ∀ n : ℕ, 0 < n → 1+q^n ≠ 0) (N : ℕ) :
    invPlus q N * (∑ j ∈ range (N+1), invMinus q (N-j) *
      (if j=0 then 1 else 2*q^(j*(j+1)/2)*invPlus q j/(1+q^j))) =
      ∑ r ∈ range (N+1), (if r=0 then 1 else 8*(-1)^r*q^(r*(r+1))/(1+q^r)^2) *
        (invMinus q (N-r)*invMinus q (N+r)) := by
  have h := finite_rank_transform q hq hu N
  simp_rw [← rank_weighted q hu, ← rank_lambert q hu]
  convert h using 2
  · apply sum_congr rfl; intros; ring
  · rename_i r hr
    simp [baileyWeight, Nat.le_of_lt_succ (mem_range.mp hr)]


private def cumProd {S : Type*} [CommMonoid S] (v : ℕ → S) (n : ℕ) : S :=
  ∏ i ∈ range n, v (i+1)

private theorem finite_lambert_domain {S : Type*} [CommRing S] [IsDomain S]
    (q : S) (v u : ℕ → S) (hv : ∀ j, 0 < j → (1-q^j)*v j = 1)
    (hu : ∀ j, 0 < j → (1+q^j)*u j = 1) (N : ℕ) :
    cumProd u N * (∑ j ∈ range (N+1), cumProd v (N-j) *
      (if j=0 then 1 else 2*q^(j*(j+1)/2)*cumProd u j*u j)) =
      ∑ r ∈ range (N+1), (if r=0 then 1 else 8*(-1)^r*q^(r*(r+1))*(u r)^2) *
        (cumProd v (N-r)*cumProd v (N+r)) := by
  let f := algebraMap S (FractionRing S)
  have huv (j : ℕ) (hj : 0 < j) : (1+(f q)^j)*f (u j) = 1 := by
    simpa only [map_mul,map_add,map_one,map_pow] using congrArg f (hu j hj)
  have hvv (j : ℕ) (hj : 0 < j) : (1-(f q)^j)*f (v j) = 1 := by
    simpa only [map_mul,map_sub,map_one,map_pow] using congrArg f (hv j hj)
  have hq (j : ℕ) (hj : 0 < j) : 1-(f q)^j ≠ 0 := left_ne_zero_of_mul_eq_one (hvv j hj)
  have hq' (j : ℕ) (hj : 0 < j) : 1+(f q)^j ≠ 0 := left_ne_zero_of_mul_eq_one (huv j hj)
  have m (j : ℕ) : f (cumProd v j) = invMinus (f q) j := by
    induction j with
    | zero => simp [cumProd,invMinus]
    | succ j ih =>
      rw [cumProd,prod_range_succ,map_mul, ← cumProd,ih,invMinus,eq_div_iff (hq _ (by omega))]
      have h := hvv (j+1) (by omega)
      linear_combination invMinus (f q) j * h
  have p (j : ℕ) : f (cumProd u j) = invPlus (f q) j := by
    induction j with
    | zero => simp [cumProd,invPlus]
    | succ j ih =>
      rw [cumProd,prod_range_succ,map_mul, ← cumProd,ih,invPlus,eq_div_iff (hq' _ (by omega))]
      have h := huv (j+1) (by omega)
      linear_combination invPlus (f q) j * h
  have fu (j : ℕ) (hj : 0 < j) : f (u j) = (1+(f q)^j)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right (huv j hj)
  apply IsFractionRing.injective S (FractionRing S)
  change f _ = f _
  simp only [map_sum,map_mul,apply_ite f,map_one,map_ofNat,map_neg,map_pow,m,p]
  have hl (j : ℕ) :
      (if j=0 then (1 : FractionRing S) else 2*(f q)^(j*(j+1)/2)*invPlus (f q) j*f (u j)) =
      (if j=0 then 1 else 2*(f q)^(j*(j+1)/2)*invPlus (f q) j/(1+(f q)^j)) := by
    by_cases hz : j=0
    · simp [hz]
    · simp [hz, fu j (by omega),div_eq_mul_inv]
  have hr (j : ℕ) :
      (if j=0 then (1 : FractionRing S) else 8*(-1)^j*(f q)^(j*(j+1))*(f (u j))^2) =
      (if j=0 then 1 else 8*(-1)^j*(f q)^(j*(j+1))/(1+(f q)^j)^2) := by
    by_cases hz : j=0
    · simp [hz]
    · simp [hz,fu j (by omega),div_eq_mul_inv]
  simp_rw [hl,hr]
  exact finite_lambert_transform (f q) hq hq' N

section Cutoff
variable {A S : Type*} [CommRing A] [IsDomain A] [CommRing S]

private def rankTerm (q : S) (u : ℕ → S) (j : ℕ) : S :=
  if j=0 then 1 else 2*q^(j*(j+1)/2)*cumProd u j*u j

private def lambertTerm (q : S) (u : ℕ → S) (r : ℕ) : S :=
  if r=0 then 1 else 8*(-1)^r*q^(r*(r+1))*(u r)^2

private theorem cum_stable (v : ℕ → S) (n : ℕ) (hv : ∀ j, n < j → v j = 1) (k : ℕ) (hk : n ≤ k) :
    cumProd v k = cumProd v n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [cumProd,prod_range_succ, ← cumProd,ih,hv _ (by omega),mul_one]

private theorem cutoff_sum (a w : ℕ → S) (c : S) (n N : ℕ) (hn : n ≤ N)
    (ha : ∀ j, n < j → a j = 0) (hw : ∀ j, j ≤ n → w j = c) :
    ∑ j ∈ range (N+1), w j*a j = c*∑ j ∈ range (n+1), a j := by
  rw [mul_sum]
  symm
  calc
    _ = ∑ j ∈ range (n+1), w j*a j := sum_congr rfl fun j hj => by
      rw [hw j (Nat.le_of_lt_succ (mem_range.mp hj))]
    _ = _ := sum_subset (range_mono (by omega)) fun j _ hj => by
      rw [ha _ (by simp only [mem_range] at hj; omega), mul_zero]

private theorem cum_unit (v : ℕ → S) (h : ∀ j, 0 < j → IsUnit (v j)) (n : ℕ) : IsUnit (cumProd v n) := by
  induction n with
  | zero => simp [cumProd]
  | succ n ih =>
    rw [cumProd, prod_range_succ, ← cumProd]
    exact ih.mul (h _ (by omega))

private theorem finite_rank_cutoff (f : A →+* S) (q : A) (v u : ℕ → A)
    (hv : ∀ j, 0 < j → (1-q^j)*v j = 1) (hu : ∀ j, 0 < j → (1+q^j)*u j = 1)
    (n : ℕ) (hn : (f q)^(n+1)=0) :
    cumProd (fun j => f (u j)) n * (∑ j ∈ range (n+1), rankTerm (f q) (fun j => f (u j)) j) =
      cumProd (fun j => f (v j)) n * ∑ j ∈ range (n+1), lambertTerm (f q) (fun j => f (u j)) j := by
  let U := fun j => f (u j)
  let V := fun j => f (v j)
  let Q := f q
  have nilp (j : ℕ) (hj : n < j) : Q^j = 0 :=
    pow_eq_zero_of_le (by omega : n+1 ≤ j) hn
  have uv (j : ℕ) (hj : n < j) : U j = 1 := by
    have h := congrArg f (hu j (by omega))
    simpa only [map_mul,map_add,map_one,map_pow,← show Q = f q from rfl,nilp j hj,add_zero,one_mul] using h
  have vv (j : ℕ) (hj : n < j) : V j = 1 := by
    have h := congrArg f (hv j (by omega))
    simpa only [map_mul,map_sub,map_one,map_pow,← show Q = f q from rfl,nilp j hj,sub_zero,one_mul] using h
  have zrank (j : ℕ) (hj : n < j) : rankTerm Q U j = 0 := by
    have h := Nat.mul_le_mul_left j (by omega : 2 ≤ j+1)
    simp [rankTerm, show j ≠ 0 by omega, nilp _ (by omega : n < j*(j+1)/2)]
  have zlam (j : ℕ) (hj : n < j) : lambertTerm Q U j = 0 := by
    have h := Nat.le_mul_of_pos_right j (by omega : 0 < j+1)
    simp [lambertTerm, show j ≠ 0 by omega, nilp _ (by omega : n < j*(j+1))]
  have h := congrArg f (finite_lambert_domain q v u hv hu (2*n))
  simp only [map_sum,map_mul,apply_ite f,map_one,map_ofNat,map_neg,map_pow,cumProd,map_prod] at h
  change cumProd U (2*n) * (∑ j ∈ range (2*n+1), cumProd V (2*n-j)*rankTerm Q U j) =
      ∑ j ∈ range (2*n+1), lambertTerm Q U j * (cumProd V (2*n-j)*cumProd V (2*n+j)) at h
  rw [cum_stable U n uv _ (by omega), cutoff_sum (rankTerm Q U) _ (cumProd V n) n (2*n)
      (by omega) zrank (fun j hj => cum_stable V n vv _ (by omega))] at h
  have rhs : (∑ j ∈ range (2*n+1), lambertTerm Q U j * (cumProd V (2*n-j)*cumProd V (2*n+j))) =
      (cumProd V n * cumProd V n) * ∑ j ∈ range (n+1), lambertTerm Q U j := by
    simp_rw [mul_comm (lambertTerm Q U _)]
    apply cutoff_sum _ _ _ _ _ (by omega) zlam
    intro j hj
    rw [cum_stable V n vv (2*n-j) (by omega), cum_stable V n vv (2*n+j) (by omega)]
  rw [rhs] at h
  have hvu : IsUnit (cumProd V n) := by
    apply cum_unit
    intro j hjpos
    have hj := congrArg f (hv j hjpos)
    simp only [map_one,map_mul,map_sub,map_pow] at hj
    exact isUnit_iff_exists_inv'.mpr ⟨_,hj⟩
  apply hvu.mul_left_cancel
  change cumProd V n * (cumProd U n * _) = cumProd V n * (cumProd V n * _)
  linear_combination h

end Cutoff



open OMA.S_mo_501319 Finset PowerSeries

/-! ### Part 1: Difference recurrence for `triangle` -/

private lemma triangle_zero_right (n : ℕ) : triangle n 0 = 0 := by
  rw [triangle]; simp

private lemma triangle_one_right (n : ℕ) : triangle n 1 = if n = 1 then 1 else 0 := by
  rw [triangle]; simp

private lemma triangle_eq_zero_of_lt {n k : ℕ} (h : n < k) : triangle n k = 0 := by
  rw [triangle]
  split_ifs <;> omega

private lemma triangle_zero_left (k : ℕ) : triangle 0 k = 0 := by
  cases k with
  | zero => exact triangle_zero_right 0
  | succ k => exact triangle_eq_zero_of_lt (Nat.succ_pos k)

private def colSum (n k : ℕ) : ℤ :=
  ∑ j ∈ range n, triangle (j + 1) k

private lemma colSum_succ (n k : ℕ) :
    colSum (n + 1) k = colSum n k + triangle (n + 1) k := by
  unfold colSum
  rw [sum_range_succ]

private lemma colSum_eq_of_ge {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    colSum n k = 1 + ∑ i ∈ range (k - 1), triangle (n - (i + 1)) (k - 1) := by
  have hn1 : n = (n - 1) + 1 := by omega
  have htri : triangle n k =
      1 + (∑ i : Fin (k - 1), triangle (n - (i.val + 1)) (k - 1)) -
      (∑ i : Fin (n - 1), triangle (i.val + 1) k) := by
    conv_lhs => rw [triangle]
    simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, hkn, ↓reduceIte]
  have hcol : colSum n k = colSum (n - 1) k + triangle n k := by
    conv_lhs => rw [hn1, colSum_succ]
    rw [← hn1]
  have hsum1 : (∑ i : Fin (k - 1), triangle (n - (i.val + 1)) (k - 1)) =
      ∑ i ∈ range (k - 1), triangle (n - (i + 1)) (k - 1) :=
    Fin.sum_univ_eq_sum_range (fun i => triangle (n - (i + 1)) (k - 1)) (k - 1)
  have hsum2 : (∑ i : Fin (n - 1), triangle (i.val + 1) k) = colSum (n - 1) k :=
    Fin.sum_univ_eq_sum_range (fun i => triangle (i + 1) k) (n - 1)
  rw [hcol, htri, hsum1, hsum2]
  ring

private lemma colSum_eq_zero_of_lt {n k : ℕ} (h : n < k) : colSum n k = 0 := by
  unfold colSum
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjlt : j < n := mem_range.mp hj
  exact triangle_eq_zero_of_lt (by omega)

private lemma triangle_diag (k : ℕ) (hk : 1 ≤ k) : triangle k k = k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [triangle_one_right]; simp
    | succ k =>
      have hge2 : 2 ≤ k + 2 := by omega
      have hcol := colSum_eq_of_ge hge2 (le_refl (k + 2))
      have hcol_prev : colSum (k + 1) (k + 2) = 0 := colSum_eq_zero_of_lt (by omega)
      have htri : triangle (k + 2) (k + 2) = colSum (k + 2) (k + 2) - colSum (k + 1) (k + 2) := by
        rw [colSum_succ]; ring
      rw [htri, hcol, hcol_prev, sub_zero]
      have hsum : ∑ i ∈ range (k + 2 - 1), triangle (k + 2 - (i + 1)) (k + 2 - 1) =
          triangle (k + 1) (k + 1) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi0
          exact triangle_eq_zero_of_lt (by omega)
        · intro h0
          have : 0 ∈ range (k + 2 - 1) := mem_range.mpr (by omega)
          exact absurd this h0
      rw [hsum, ih (by omega)]
      push_cast
      ring

private lemma triangle_rec_gt {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    triangle n k = triangle (n - 1) (k - 1) - triangle (n - k) (k - 1) := by
  have hn1 : n = (n - 1) + 1 := by omega
  have hdiff : triangle n k = colSum n k - colSum (n - 1) k := by
    conv_rhs => rw [hn1, colSum_succ]
    rw [← hn1]; ring
  rw [hdiff, colSum_eq_of_ge hk (by omega), colSum_eq_of_ge hk (by omega)]
  set m := k - 1
  have hm1 : 1 ≤ m := by omega
  have hrm : range m = range ((m - 1) + 1) := by congr 1; omega
  have h1 : ∑ i ∈ range m, triangle (n - (i + 1)) m =
      triangle (n - 1) m + ∑ i ∈ range (m - 1), triangle (n - (i + 2)) m := by
    rw [hrm, sum_range_succ', zero_add, add_comm]
  have h2 : ∑ i ∈ range m, triangle (n - 1 - (i + 1)) m =
      (∑ i ∈ range (m - 1), triangle (n - (i + 2)) m) + triangle (n - k) m := by
    rw [hrm, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      congr 1; omega
    · congr 1; omega
  rw [h1, h2]
  ring

private lemma triangle_rec (n k : ℕ) (hk : 2 ≤ k) :
    triangle n k = (if n = k then 1 else 0) + triangle (n - 1) (k - 1) - triangle (n - k) (k - 1) := by
  by_cases hlt : n < k
  · have h1 : triangle n k = 0 := triangle_eq_zero_of_lt hlt
    have h2 : triangle (n - 1) (k - 1) = 0 := triangle_eq_zero_of_lt (by omega)
    have h3 : triangle (n - k) (k - 1) = 0 := by
      have : n - k = 0 := by omega
      rw [this]; exact triangle_zero_left _
    simp [h1, h2, h3, show n ≠ k by omega]
  · by_cases heq : n = k
    · subst heq
      have h1 : triangle n n = n := triangle_diag n (by omega)
      have h2 : triangle (n - 1) (n - 1) = (n - 1 : ℕ) := triangle_diag (n - 1) (by omega)
      have h3 : triangle (n - n) (n - 1) = 0 := by rw [Nat.sub_self]; exact triangle_zero_left _
      simp only [↓reduceIte, h1, h2, h3, sub_zero]
      have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      linarith
    · simp only [heq, ↓reduceIte, zero_add]
      exact triangle_rec_gt hk (by omega)

/-! ### Part 2: PowerSeries helpers and universal functional equation -/

private noncomputable def invOneSub (v : ℤ) (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if d ∣ n then v ^ (n / d) else 0

private lemma coeff_invOneSub (v : ℤ) (d n : ℕ) :
    PowerSeries.coeff n (invOneSub v d) = if d ∣ n then v ^ (n / d) else 0 := by
  simp [invOneSub]

private lemma one_sub_mul_invOneSub (v : ℤ) (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ d) * invOneSub v d = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    coeff_invOneSub, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ d ≤ 0 := by omega
    simp [hnot]
  · simp only [hn0, ↓reduceIte]
    by_cases hle : d ≤ n
    · simp only [hle, ↓reduceIte, coeff_invOneSub]
      by_cases hdvd : d ∣ n
      · obtain ⟨q, hq⟩ := hdvd
        have hqpos : 1 ≤ q := by
          rcases q with _ | q
          · simp at hq; omega
          · omega
        have hsub : n - d = d * (q - 1) := by
          rw [hq, Nat.mul_sub_left_distrib, mul_one]
        have hdvd' : d ∣ n - d := ⟨q - 1, hsub⟩
        have hdiv1 : n / d = q := by rw [hq, Nat.mul_div_right q hd]
        have hdiv2 : (n - d) / d = q - 1 := by rw [hsub, Nat.mul_div_right (q - 1) hd]
        simp only [show d ∣ n from ⟨q, hq⟩, hdvd', ↓reduceIte, hdiv1, hdiv2]
        have hpow : v ^ q = v * v ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, sub_self]
      · have hndvd : ¬ d ∣ n - d := by
          intro ⟨q, hq⟩
          apply hdvd
          exact ⟨q + 1, by rw [Nat.mul_add, mul_one]; omega⟩
        simp [hdvd, hndvd]
    · have hndvd : ¬ d ∣ n := by
        intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      simp [hle, hndvd]

private lemma coeff_mul_eq_zero_of_vanish {p q : PowerSeries ℤ} {d : ℕ}
    (hp : ∀ t < d, PowerSeries.coeff t p = 0) {n : ℕ} (hn : n < d) :
    PowerSeries.coeff n (p * q) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [hp ab.1 (by omega), zero_mul]

private lemma coeff_mul_eq_zero_of_vanish_right {p q : PowerSeries ℤ} {d : ℕ}
    (hq : ∀ t < d, PowerSeries.coeff t q = 0) {n : ℕ} (hn : n < d) :
    PowerSeries.coeff n (p * q) = 0 := by
  rw [mul_comm]
  exact coeff_mul_eq_zero_of_vanish hq hn

private lemma coeff_mul_eq_zero_of_vanish_both {p q : PowerSeries ℤ} {d1 d2 : ℕ}
    (hp : ∀ t < d1, PowerSeries.coeff t p = 0)
    (hq : ∀ t < d2, PowerSeries.coeff t q = 0) {n : ℕ} (hn : n < d1 + d2) :
    PowerSeries.coeff n (p * q) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases h1 : ab.1 < d1
  · rw [hp ab.1 h1, zero_mul]
  · rw [hq ab.2 (by omega), mul_zero]

private noncomputable def colPS (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => triangle n k

private lemma colPS_one : colPS 1 = PowerSeries.X := by
  ext n
  simp [colPS, triangle_one_right, PowerSeries.coeff_X]

private lemma colPS_vanish (k n : ℕ) (h : n < k) : PowerSeries.coeff n (colPS k) = 0 := by
  simp [colPS, triangle_eq_zero_of_lt h]

private lemma colPS_rec (k : ℕ) (hk : 1 ≤ k) :
    colPS (k + 1) = (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) +
      ((PowerSeries.X : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * colPS k := by
  ext n
  rw [sub_mul, map_add, map_sub, PowerSeries.coeff_X_pow]
  have hX1 : PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) * colPS k) =
      if 1 ≤ n then triangle (n - 1) k else 0 := by
    simpa [pow_one, colPS] using
      PowerSeries.coeff_X_pow_mul' (R := ℤ) (p := colPS k) (n := 1) (d := n)
  have hXk : PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ (k + 1) * colPS k) =
      if k + 1 ≤ n then triangle (n - (k + 1)) k else 0 := by
    simpa [colPS] using
      PowerSeries.coeff_X_pow_mul' (R := ℤ) (p := colPS k) (n := k + 1) (d := n)
  rw [hX1, hXk]
  simp only [colPS, PowerSeries.coeff_mk]
  have hrec := triangle_rec n (k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hrec
  rw [hrec]
  by_cases hn0 : n = 0
  · subst hn0
    simp [triangle_zero_left]
  · have h1le : 1 ≤ n := by omega
    simp only [h1le, ↓reduceIte]
    by_cases hle : k + 1 ≤ n
    · simp [hle]; ring
    · have hsub0 : n - (k + 1) = 0 := by omega
      simp [hle, hsub0, triangle_zero_left]

private noncomputable def gSum (v : ℤ) (m K : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ range K, (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m) ^ (k + 1) * colPS (k + 1)

private lemma coeff_gSum_term_vanish (v : ℤ) (m k n : ℕ) (hn : n < (m + 1) * (k + 1)) :
    PowerSeries.coeff n
      ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m) ^ (k + 1) * colPS (k + 1)) = 0 := by
  rw [mul_pow, ← pow_mul, ← map_pow, mul_assoc]
  rw [PowerSeries.coeff_C_mul]
  have h0 : PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ (m * (k + 1)) * colPS (k + 1)) = 0 := by
    apply coeff_mul_eq_zero_of_vanish_both (d1 := m * (k + 1)) (d2 := k + 1)
    · intro t ht
      rw [PowerSeries.coeff_X_pow]
      simp [show t ≠ m * (k + 1) by omega]
    · intro t ht
      exact colPS_vanish (k + 1) t ht
    · nlinarith
  rw [h0, mul_zero]

private lemma gSum_func_eq (v : ℤ) (m K : ℕ) :
    (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gSum v m (K + 1) +
      (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gSum v (m + 1) K =
      (∑ k ∈ range (K + 1), (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) ^ (k + 1)) -
        (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) *
          ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m) ^ (K + 1) * colPS (K + 1)) := by
  set u := PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m
  set w := PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)
  have hwu : w = u * PowerSeries.X := by
    simp only [u, w, pow_succ]
    ring
  have hg_split : gSum v m (K + 1) = gSum v m K + u ^ (K + 1) * colPS (K + 1) := by
    unfold gSum
    rw [sum_range_succ]
  have hfirst : gSum v m (K + 1) = w + ∑ k ∈ range K, u ^ (k + 2) * colPS (k + 2) := by
    unfold gSum
    rw [sum_range_succ', pow_one, colPS_one, add_comm]
    congr 1
    rw [hwu]
  have hmain : gSum v m (K + 1) - w * gSum v m K + w * gSum v (m + 1) K =
      ∑ k ∈ range (K + 1), w ^ (k + 1) := by
    rw [hfirst]
    unfold gSum
    change w + (∑ k ∈ range K, u ^ (k + 2) * colPS (k + 2)) -
        w * (∑ k ∈ range K, u ^ (k + 1) * colPS (k + 1)) +
        w * (∑ k ∈ range K, w ^ (k + 1) * colPS (k + 1)) =
      ∑ k ∈ range (K + 1), w ^ (k + 1)
    rw [Finset.mul_sum, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib, add_assoc,
      ← Finset.sum_add_distrib]
    conv_rhs => rw [sum_range_succ', pow_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [colPS_rec (k + 1) (by omega)]
    have hp1 : w * (u ^ (k + 1) * colPS (k + 1)) = u ^ (k + 2) * (PowerSeries.X * colPS (k + 1)) := by
      rw [hwu, pow_succ]; ring
    have hp2 : w * (w ^ (k + 1) * colPS (k + 1)) =
        u ^ (k + 2) * ((PowerSeries.X : PowerSeries ℤ) ^ (k + 2) * colPS (k + 1)) := by
      rw [hwu, mul_pow, pow_succ, pow_succ]; ring
    have hp3 : u ^ (k + 2) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 2) = w ^ (k + 2) := by
      rw [hwu, ← mul_pow]
    rw [hp1, hp2, ← hp3]
    ring
  calc
    (1 - w) * gSum v m (K + 1) + w * gSum v (m + 1) K
        = gSum v m (K + 1) - w * (gSum v m K + u ^ (K + 1) * colPS (K + 1)) + w * gSum v (m + 1) K := by
          conv_lhs => rw [sub_mul, one_mul, hg_split]
          rw [← hg_split]
    _ = (gSum v m (K + 1) - w * gSum v m K + w * gSum v (m + 1) K) - w * (u ^ (K + 1) * colPS (K + 1)) := by
          ring
    _ = (∑ k ∈ range (K + 1), w ^ (k + 1)) - w * (u ^ (K + 1) * colPS (K + 1)) := by
          rw [hmain]

private lemma coeff_gSum_stable (v : ℤ) (m K n : ℕ) (hK : n ≤ K) :
    PowerSeries.coeff n (gSum v m K) = PowerSeries.coeff n (gSum v m n) := by
  induction K with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ K ih =>
    by_cases hEq : n = K + 1
    · subst hEq; rfl
    · have hle : n ≤ K := by omega
      unfold gSum
      rw [sum_range_succ, map_add]
      have hz : PowerSeries.coeff n
          ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m) ^ (K + 1) * colPS (K + 1)) = 0 :=
        coeff_gSum_term_vanish v m K n (by nlinarith)
      rw [hz, add_zero]
      exact ih hle

private noncomputable def gPS (v : ℤ) (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (gSum v m n)

private lemma coeff_gPS_eq_gSum (v : ℤ) (m K n : ℕ) (hK : n ≤ K) :
    PowerSeries.coeff n (gPS v m) = PowerSeries.coeff n (gSum v m K) := by
  simp only [gPS, PowerSeries.coeff_mk]
  exact (coeff_gSum_stable v m K n hK).symm

private lemma gPS_vanish (v : ℤ) (m n : ℕ) (hn : n ≤ m) :
    PowerSeries.coeff n (gPS v m) = 0 := by
  rw [coeff_gPS_eq_gSum v m n n (le_refl n)]
  unfold gSum
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  exact coeff_gSum_term_vanish v m k n (by nlinarith)

private lemma coeff_geom_partial (v : ℤ) (d K n : ℕ) (hd : 0 < d) (hK : n ≤ K) :
    PowerSeries.coeff n (∑ k ∈ range K, (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ d) ^ (k + 1)) =
      PowerSeries.coeff n (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ d * invOneSub v d) := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [map_sum]
  have hterm (k : ℕ) :
      PowerSeries.coeff n ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ d) ^ (k + 1)) =
        if n = d * (k + 1) then v ^ (k + 1) else 0 := by
    rw [mul_pow, ← pow_mul, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hle : d ≤ n
  · simp only [hle, ↓reduceIte, coeff_invOneSub]
    by_cases hdvd : d ∣ n - d
    · obtain ⟨q, hq⟩ := hdvd
      have hn : n = d * (q + 1) := by rw [Nat.mul_add, mul_one]; omega
      have hdiv : (n - d) / d = q := by rw [hq, Nat.mul_div_right q hd]
      have hqlt : q < K := by nlinarith
      simp only [show d ∣ n - d from ⟨q, hq⟩, ↓reduceIte, hdiv]
      rw [Finset.sum_eq_single q]
      · simp [hn, pow_succ, mul_comm]
      · intro k _ hkq
        have : n ≠ d * (k + 1) := by
          intro heq
          have : q + 1 = k + 1 := Nat.eq_of_mul_eq_mul_left hd (hn.symm.trans heq)
          omega
        simp [this]
      · intro hqmem
        exact absurd (mem_range.mpr hqlt) hqmem
    · simp only [hdvd, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : n ≠ d * (k + 1) := by
        intro heq
        apply hdvd
        exact ⟨k, by rw [heq, Nat.mul_add, mul_one, Nat.add_sub_cancel]⟩
      simp [this]
  · simp only [hle, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : n ≠ d * (k + 1) := by nlinarith
    simp [this]

private lemma gPS_func_eq (v : ℤ) (m : ℕ) :
    (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gPS v m +
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * gPS v (m + 1) =
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub v (m + 1) := by
  ext n
  have hfe := congr_arg (PowerSeries.coeff n) (gSum_func_eq v m n)
  have hl1 : PowerSeries.coeff n
      ((1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gPS v m) =
      PowerSeries.coeff n
        ((1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gSum v m (n + 1)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [coeff_gPS_eq_gSum v m (n + 1) ab.2 (by omega)]
  have hl2 : PowerSeries.coeff n
      ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gPS v (m + 1)) =
      PowerSeries.coeff n
        ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gSum v (m + 1) n) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [coeff_gPS_eq_gSum v (m + 1) n ab.2 (by omega)]
  have hrem : PowerSeries.coeff n
      ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) *
        ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m) ^ (n + 1) * colPS (n + 1))) = 0 := by
    apply coeff_mul_eq_zero_of_vanish_right (d := n + 1)
    · intro t ht
      exact coeff_gSum_term_vanish v m n t (by nlinarith)
    · omega
  rw [map_add, hl1, hl2, ← map_add, hfe, map_sub, hrem, sub_zero]
  exact coeff_geom_partial v (m + 1) (n + 1) n (by omega) (by omega)

/-! ### Part 3: Uniqueness of solutions to the functional equation -/

private lemma func_eq_unique (v : ℤ) (F G : ℕ → PowerSeries ℤ)
    (hF : ∀ m, (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * F m +
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * F (m + 1) =
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub v (m + 1))
    (hG : ∀ m, (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * G m +
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * G (m + 1) =
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub v (m + 1))
    (hFv : ∀ m n, n ≤ m → PowerSeries.coeff n (F m) = 0)
    (hGv : ∀ m n, n ≤ m → PowerSeries.coeff n (G m) = 0) :
    ∀ n m, PowerSeries.coeff n (F m) = PowerSeries.coeff n (G m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m
    by_cases hle : n ≤ m
    · rw [hFv m n hle, hGv m n hle]
    · have hsub : F m - G m =
          PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) *
            ((F m - G m) - (F (m + 1) - G (m + 1))) := by
        have h1 := hF m
        have h2 := hG m
        have h3 : (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * (F m - G m) +
            PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * (F (m + 1) - G (m + 1)) = 0 := by
          linear_combination h1 - h2
        linear_combination h3
      have hc := congr_arg (PowerSeries.coeff n) hsub
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at hc
      have hmle : m + 1 ≤ n := by omega
      simp only [hmle, ↓reduceIte, map_sub] at hc
      have h1 := ih (n - (m + 1)) (by omega) m
      have h2 := ih (n - (m + 1)) (by omega) (m + 1)
      rw [h1, h2] at hc
      simp at hc
      linarith

/-! ### Part 4: Kluyver's divisor-sum identity at `v = 1` -/

private noncomputable def pochQ : ℕ → PowerSeries ℤ
  | 0 => 1
  | k + 1 => pochQ k * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1))

private noncomputable def invPoch1 (m : ℕ) : ℕ → PowerSeries ℤ
  | 0 => 1
  | k + 1 => invPoch1 m k * invOneSub 1 (m + 1 + k)

private lemma invPoch1_shift (m k : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * invPoch1 m (k + 1) = invPoch1 (m + 1) k := by
  induction k with
  | zero =>
    simp only [invPoch1, one_mul, add_zero]
    have h := one_sub_mul_invOneSub 1 (m + 1) (by omega)
    simpa using h
  | succ k ih =>
    conv_lhs => rw [invPoch1]
    rw [← mul_assoc, ih]
    conv_rhs => rw [invPoch1]
    congr 2; omega

private noncomputable def err1 (m k : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k * invPoch1 m (k + 1)

private lemma err1_telescope (m k : ℕ) :
    err1 m k - err1 m (k + 1) =
      (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k * invPoch1 (m + 1) (k + 1) := by
  unfold err1
  have hmul : invPoch1 m (k + 1) =
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1 + (k + 1))) * invPoch1 m (k + 2) := by
    conv_rhs => rw [invPoch1]
    rw [mul_left_comm (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1 + (k + 1))) (invPoch1 m (k + 1))]
    have h := one_sub_mul_invOneSub 1 (m + 1 + (k + 1)) (by omega)
    simp only [map_one, one_mul] at h
    rw [h, mul_one]
  have hcancel : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1 + (k + 1))) -
      (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) =
      1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) := by
    rw [pow_add]; ring
  have hpow : (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (k + 1)) =
      (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) := by
    rw [mul_add, mul_one, pow_add]
  calc
    (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k * invPoch1 m (k + 1) -
        (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (k + 1)) * pochQ (k + 1) * invPoch1 m (k + 2)
        = (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k *
            ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1 + (k + 1))) * invPoch1 m (k + 2)) -
          (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) *
            (pochQ k * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1))) * invPoch1 m (k + 2) := by
          conv_lhs => rw [hmul]
          rw [hpow, pochQ]
    _ = (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k *
          (((1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1 + (k + 1))) -
            (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) *
              (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1))) * invPoch1 m (k + 2)) := by
          ring
    _ = (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k *
          ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * invPoch1 m (k + 2)) := by
          rw [hcancel]
    _ = (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k * invPoch1 (m + 1) (k + 1) := by
          rw [invPoch1_shift]

private noncomputable def rSum (m K : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ range K, (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (k + 1)) * pochQ k * invPoch1 m (k + 1)

private lemma rSum_func_eq (m K : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * rSum m (K + 1) +
      (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * rSum (m + 1) K =
      (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub 1 (m + 1) -
        (PowerSeries.X : PowerSeries ℤ) ^ (2 * (m + 1)) * err1 m K := by
  set u := (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)
  have hr1 : (1 - u) * rSum m (K + 1) =
      u + ∑ k ∈ range K, u ^ (k + 2) * pochQ (k + 1) * invPoch1 (m + 1) (k + 1) := by
    unfold rSum
    rw [sum_range_succ', mul_add, Finset.mul_sum]
    have h0 : (1 - u) * ((PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (0 + 1)) * pochQ 0 * invPoch1 m 1) = u := by
      simp only [zero_add, mul_one, pochQ, invPoch1, one_mul, add_zero]
      rw [mul_left_comm (1 - u) u (invOneSub 1 (m + 1))]
      have h := one_sub_mul_invOneSub 1 (m + 1) (by omega)
      simp only [map_one, one_mul] at h
      rw [h, mul_one]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (k + 1 + 1)) = u ^ (k + 2) := by
      rw [← pow_mul]
    rw [hp]
    calc
      (1 - u) * (u ^ (k + 2) * pochQ (k + 1) * invPoch1 m (k + 2))
          = u ^ (k + 2) * pochQ (k + 1) * ((1 - u) * invPoch1 m (k + 2)) := by ring
      _ = u ^ (k + 2) * pochQ (k + 1) * invPoch1 (m + 1) (k + 1) := by
          rw [invPoch1_shift]
  have hr2 : u * rSum (m + 1) K =
      ∑ k ∈ range K, u ^ (k + 2) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) * pochQ k *
        invPoch1 (m + 1) (k + 1) := by
    unfold rSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : u * (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1 + 1) * (k + 1)) =
        u ^ (k + 2) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) := by
      simp only [u, ← pow_mul, ← pow_add]
      congr 1; ring
    calc
      u * ((PowerSeries.X : PowerSeries ℤ) ^ ((m + 1 + 1) * (k + 1)) * pochQ k * invPoch1 (m + 1) (k + 1))
          = (u * (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1 + 1) * (k + 1))) * pochQ k * invPoch1 (m + 1) (k + 1) := by
            ring
      _ = u ^ (k + 2) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) * pochQ k * invPoch1 (m + 1) (k + 1) := by
            rw [hp]
  have hcombine :
      (∑ k ∈ range K, u ^ (k + 2) * pochQ (k + 1) * invPoch1 (m + 1) (k + 1)) +
      (∑ k ∈ range K, u ^ (k + 2) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) * pochQ k * invPoch1 (m + 1) (k + 1)) =
      u ^ 2 * ∑ k ∈ range K, (err1 m k - err1 m (k + 1)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [err1_telescope]
    have hp1 : u ^ (k + 2) = u ^ 2 * (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) := by
      simp only [u, ← pow_mul, ← pow_add]
      congr 1; ring
    rw [hp1, pochQ]
    ring
  have htele : ∀ N, ∑ k ∈ range N, (err1 m k - err1 m (k + 1)) = err1 m 0 - err1 m N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]; ring
  have herr0 : err1 m 0 = invOneSub 1 (m + 1) := by
    simp [err1, pochQ, invPoch1]
  have hu2 : u + u ^ 2 * invOneSub 1 (m + 1) = u * invOneSub 1 (m + 1) := by
    have h := one_sub_mul_invOneSub 1 (m + 1) (by omega)
    simp only [map_one, one_mul] at h
    calc
      u + u ^ 2 * invOneSub 1 (m + 1) = u * ((1 - u) * invOneSub 1 (m + 1)) + u ^ 2 * invOneSub 1 (m + 1) := by
        rw [h, mul_one]
      _ = u * invOneSub 1 (m + 1) := by ring
  have hu2pow : u ^ 2 = (PowerSeries.X : PowerSeries ℤ) ^ (2 * (m + 1)) := by
    simp only [u, ← pow_mul]
    congr 1; ring
  rw [hr1, hr2, add_assoc, hcombine, htele K, herr0, mul_sub, ← add_sub_assoc, hu2, hu2pow]

private lemma coeff_rSum_stable (m K n : ℕ) (hK : n ≤ K) :
    PowerSeries.coeff n (rSum m K) = PowerSeries.coeff n (rSum m n) := by
  induction K with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ K ih =>
    by_cases hEq : n = K + 1
    · subst hEq; rfl
    · have hle : n ≤ K := by omega
      unfold rSum
      rw [sum_range_succ, map_add]
      have hz : PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (K + 1)) * pochQ K * invPoch1 m (K + 1)) = 0 := by
        rw [mul_assoc]
        apply coeff_mul_eq_zero_of_vanish (d := (m + 1) * (K + 1))
        · intro t ht
          rw [PowerSeries.coeff_X_pow]
          simp [show t ≠ (m + 1) * (K + 1) by omega]
        · nlinarith
      rw [hz, add_zero]
      exact ih hle

private noncomputable def rPS (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (rSum m n)

private lemma coeff_rPS_eq_rSum (m K n : ℕ) (hK : n ≤ K) :
    PowerSeries.coeff n (rPS m) = PowerSeries.coeff n (rSum m K) := by
  simp only [rPS, PowerSeries.coeff_mk]
  exact (coeff_rSum_stable m K n hK).symm

private lemma rPS_vanish (m n : ℕ) (hn : n ≤ m) :
    PowerSeries.coeff n (rPS m) = 0 := by
  rw [coeff_rPS_eq_rSum m n n (le_refl n)]
  unfold rSum
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [mul_assoc]
  apply coeff_mul_eq_zero_of_vanish (d := (m + 1) * (k + 1))
  · intro t ht
    rw [PowerSeries.coeff_X_pow]
    simp [show t ≠ (m + 1) * (k + 1) by omega]
  · nlinarith

private lemma rPS_func_eq (m : ℕ) :
    (1 - PowerSeries.C (1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * rPS m +
      PowerSeries.C (1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * rPS (m + 1) =
      PowerSeries.C (1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub 1 (m + 1) := by
  simp only [map_one, one_mul]
  ext n
  have hfe := congr_arg (PowerSeries.coeff n) (rSum_func_eq m n)
  have hl1 : PowerSeries.coeff n ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * rPS m) =
      PowerSeries.coeff n ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * rSum m (n + 1)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [coeff_rPS_eq_rSum m (n + 1) ab.2 (by omega)]
  have hl2 : PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * rPS (m + 1)) =
      PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * rSum (m + 1) n) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [coeff_rPS_eq_rSum (m + 1) n ab.2 (by omega)]
  have hrem : PowerSeries.coeff n
      ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (m + 1)) * err1 m n) = 0 := by
    unfold err1
    rw [← mul_assoc, ← mul_assoc, ← pow_add, mul_assoc]
    apply coeff_mul_eq_zero_of_vanish (d := 2 * (m + 1) + (m + 1) * n)
    · intro t ht
      rw [PowerSeries.coeff_X_pow]
      simp [show t ≠ 2 * (m + 1) + (m + 1) * n by omega]
    · nlinarith
  rw [map_add, hl1, hl2, ← map_add, hfe, map_sub, hrem, sub_zero]

private lemma pochQ_mul_invPoch1_zero (k : ℕ) :
    pochQ k * invPoch1 0 (k + 1) = invOneSub 1 (k + 1) := by
  induction k with
  | zero => simp [pochQ, invPoch1]
  | succ k ih =>
    rw [pochQ, invPoch1]
    have hcancel : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * invOneSub 1 (k + 1) = 1 := by
      have h := one_sub_mul_invOneSub 1 (k + 1) (by omega)
      simpa using h
    calc
      pochQ k * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) *
          (invPoch1 0 (k + 1) * invOneSub 1 (0 + 1 + (k + 1)))
          = (pochQ k * invPoch1 0 (k + 1)) *
              (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * invOneSub 1 (k + 2) := by
            have : 0 + 1 + (k + 1) = k + 2 := by omega
            rw [this]; ring
      _ = invOneSub 1 (k + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * invOneSub 1 (k + 2) := by
            rw [ih]
      _ = ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * invOneSub 1 (k + 1)) * invOneSub 1 (k + 2) := by
            ring
      _ = invOneSub 1 (k + 2) := by rw [hcancel, one_mul]

private lemma coeff_gPS_one_zero (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n (gPS 1 0) = (n.divisors.card : ℤ) := by
  have heq := func_eq_unique 1 (gPS 1) rPS (gPS_func_eq 1) rPS_func_eq (gPS_vanish 1) rPS_vanish n 0
  rw [heq, coeff_rPS_eq_rSum 0 n n (le_refl n)]
  unfold rSum
  rw [map_sum]
  have hterm (k : ℕ) (hk : k ∈ range n) :
      PowerSeries.coeff n
        ((PowerSeries.X : PowerSeries ℤ) ^ ((0 + 1) * (k + 1)) * pochQ k * invPoch1 0 (k + 1)) =
      if (k + 1) ∣ n then 1 else 0 := by
    have hklt : k < n := mem_range.mp hk
    rw [zero_add, one_mul, mul_assoc, pochQ_mul_invPoch1_zero, PowerSeries.coeff_X_pow_mul']
    have hle : k + 1 ≤ n := by omega
    simp only [hle, ↓reduceIte, coeff_invOneSub, one_pow]
    by_cases h : (k + 1) ∣ n
    · have h' : (k + 1) ∣ n - (k + 1) := by
        obtain ⟨q, hq⟩ := h
        exact ⟨q - 1, by rw [Nat.mul_sub_left_distrib, mul_one]; omega⟩
      simp [h, h']
    · have h' : ¬ (k + 1) ∣ n - (k + 1) := by
        intro ⟨q, hq⟩
        apply h
        exact ⟨q + 1, by rw [Nat.mul_add, mul_one]; omega⟩
      simp [h, h']
  rw [Finset.sum_congr rfl hterm]
  have hcard : (∑ k ∈ range n, (if (k + 1) ∣ n then (1 : ℤ) else 0)) =
      ((Finset.Icc 1 n).filter (fun d => d ∣ n)).card := by
    rw [Finset.sum_boole]
    norm_cast
    refine Finset.card_bij (fun k _ => k + 1) ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_range, mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    · intro a _ b _ h; omega
    · intro d hd
      simp only [mem_filter, mem_Icc] at hd
      refine ⟨d - 1, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      exact ⟨by omega, by simpa [show d - 1 + 1 = d by omega] using hd.2⟩
  have hdiv : (Finset.Icc 1 n).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, hn.ne'⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩, hd⟩
  rw [hcard, hdiv]

/-! ### Part 5: Iterated Lovejoy series for `gPS (-1) 0` -/

private lemma gPS_neg_one_step (m : ℕ) :
    gPS (-1) m =
      - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub (-1) (m + 1) * invOneSub (-1) (m + 1) +
        (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub (-1) (m + 1) * gPS (-1) (m + 1) := by
  have hfe := gPS_func_eq (-1) m
  have hinv := one_sub_mul_invOneSub (-1) (m + 1) (by omega)
  have h1 : (1 - PowerSeries.C (-1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gPS (-1) m =
      PowerSeries.C (-1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub (-1) (m + 1) -
        PowerSeries.C (-1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * gPS (-1) (m + 1) := by
    linear_combination hfe
  have h2 := congr_arg (fun p => invOneSub (-1) (m + 1) * p) h1
  rw [← mul_assoc, mul_comm (invOneSub (-1) (m + 1)), hinv, one_mul] at h2
  rw [h2]
  simp only [map_neg, map_one]
  ring

private lemma gPS_neg_one_iter (K : ℕ) :
    gPS (-1) 0 =
      - (∑ j ∈ Finset.Icc 1 K,
          (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
          (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) +
      (PowerSeries.X : PowerSeries ℤ) ^ (K * (K + 1) / 2) *
        (∏ i ∈ Finset.Icc 1 K, invOneSub (-1) i) * gPS (-1) K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, gPS_neg_one_step K]
    have htri : K * (K + 1) / 2 + (K + 1) = (K + 1) * (K + 1 + 1) / 2 := by
      obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self K).two_dvd
      have ht2 : (K + 1) * (K + 1 + 1) = 2 * (t + (K + 1)) := by linarith
      rw [ht, ht2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : K + 1 ∉ Finset.Icc 1 K := by simp
    have hsum : ∑ j ∈ Finset.Icc 1 (K + 1),
          (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
          (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j =
        (∑ j ∈ Finset.Icc 1 K,
          (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
          (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) +
        (PowerSeries.X : PowerSeries ℤ) ^ ((K + 1) * (K + 1 + 1) / 2) *
          (∏ i ∈ Finset.Icc 1 (K + 1), invOneSub (-1) i) * invOneSub (-1) (K + 1) := by
      conv_lhs => rw [hIcc, Finset.sum_insert hnotmem, add_comm]
    have hprod : ∏ i ∈ Finset.Icc 1 (K + 1), invOneSub (-1) i =
        (∏ i ∈ Finset.Icc 1 K, invOneSub (-1) i) * invOneSub (-1) (K + 1) := by
      conv_lhs => rw [hIcc, Finset.prod_insert hnotmem, mul_comm]
    have hpow : (PowerSeries.X : PowerSeries ℤ) ^ (K * (K + 1) / 2) *
        (PowerSeries.X : PowerSeries ℤ) ^ (K + 1) =
        (PowerSeries.X : PowerSeries ℤ) ^ ((K + 1) * (K + 1 + 1) / 2) := by
      rw [← pow_add, htri]
    rw [hsum, hprod]
    calc
      - (∑ j ∈ Finset.Icc 1 K,
            (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
            (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) +
          (PowerSeries.X : PowerSeries ℤ) ^ (K * (K + 1) / 2) *
            (∏ i ∈ Finset.Icc 1 K, invOneSub (-1) i) *
            (- (PowerSeries.X : PowerSeries ℤ) ^ (K + 1) * invOneSub (-1) (K + 1) * invOneSub (-1) (K + 1) +
              (PowerSeries.X : PowerSeries ℤ) ^ (K + 1) * invOneSub (-1) (K + 1) * gPS (-1) (K + 1))
          = - (∑ j ∈ Finset.Icc 1 K,
              (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
              (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) -
            ((PowerSeries.X : PowerSeries ℤ) ^ (K * (K + 1) / 2) * (PowerSeries.X : PowerSeries ℤ) ^ (K + 1)) *
              ((∏ i ∈ Finset.Icc 1 K, invOneSub (-1) i) * invOneSub (-1) (K + 1)) * invOneSub (-1) (K + 1) +
            ((PowerSeries.X : PowerSeries ℤ) ^ (K * (K + 1) / 2) * (PowerSeries.X : PowerSeries ℤ) ^ (K + 1)) *
              ((∏ i ∈ Finset.Icc 1 K, invOneSub (-1) i) * invOneSub (-1) (K + 1)) * gPS (-1) (K + 1) := by
            ring
      _ = _ := by rw [hpow]; ring

private lemma coeff_gPS_neg_one_zero (n : ℕ) (_hn : 0 < n) :
    PowerSeries.coeff n (gPS (-1) 0) =
      - PowerSeries.coeff n (∑ j ∈ Finset.Icc 1 n,
          (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
          (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) := by
  have hiter := congr_arg (PowerSeries.coeff n) (gPS_neg_one_iter n)
  rw [map_add, map_neg] at hiter
  have hrem : PowerSeries.coeff n
      ((PowerSeries.X : PowerSeries ℤ) ^ (n * (n + 1) / 2) *
        (∏ i ∈ Finset.Icc 1 n, invOneSub (-1) i) * gPS (-1) n) = 0 := by
    apply coeff_mul_eq_zero_of_vanish_right (d := n + 1)
    · intro t ht
      exact gPS_vanish (-1) n t (by omega)
    · omega
  rw [hrem, add_zero] at hiter
  exact hiter

/-! ### Part 6: Relating `oddColumnSum` to `gPS 1 0` and `gPS (-1) 0` -/

private lemma coeff_gPS_zero (v : ℤ) (n : ℕ) (_hn : 0 < n) :
    PowerSeries.coeff n (gPS v 0) = ∑ k ∈ Finset.Icc 1 n, v ^ k * triangle n k := by
  rw [coeff_gPS_eq_gSum v 0 n n (le_refl n)]
  unfold gSum
  rw [map_sum]
  have hterm (k : ℕ) :
      PowerSeries.coeff n ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ 0) ^ (k + 1) * colPS (k + 1)) =
        v ^ (k + 1) * triangle n (k + 1) := by
    rw [pow_zero, mul_one, ← map_pow, PowerSeries.coeff_C_mul]
    simp [colPS]
  simp_rw [hterm]
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_Icc] at hk
    exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

private lemma two_mul_oddColumnSum (n : ℕ) (hn : 0 < n) :
    2 * oddColumnSum n = (n.divisors.card : ℤ) - PowerSeries.coeff n (gPS (-1) 0) := by
  have h1 : (n.divisors.card : ℤ) = ∑ k ∈ Finset.Icc 1 n, triangle n k := by
    rw [← coeff_gPS_one_zero n hn, coeff_gPS_zero 1 n hn]
    simp
  have h2 := coeff_gPS_zero (-1) n hn
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hodd : oddColumnSum n = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % 2 = 1), triangle n k := by
    unfold oddColumnSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [hodd, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hp : k % 2 = 1
  · have hpow : (-1 : ℤ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hp)
    simp [hp, hpow]; ring
  · have hpow : (-1 : ℤ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
    simp [hp, hpow]

/-! ### Part 7: Cancellation of `θ₄` and parity characterization of `targetCount` -/

private lemma cancel_of_coeff_zero_eq_one {A P : PowerSeries ℤ}
    (hA : PowerSeries.coeff 0 A = 1) (hAP : A * P = 0) : P = 0 := by
  ext n
  simp only [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congr_arg (PowerSeries.coeff n) hAP
    rw [PowerSeries.coeff_mul, map_zero] at hc
    rw [Finset.sum_eq_single (0, n)] at hc
    · rw [hA, one_mul] at hc
      exact hc
    · intro x hx hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx2 : x.2 < n := by
        rcases x with ⟨a, b⟩
        dsimp at hsum hne ⊢
        have ha0 : a ≠ 0 := by
          intro ha
          apply hne
          exact Prod.ext ha (by omega)
        omega
      rw [ih x.2 hx2, mul_zero]
    · intro hmem
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) hmem

private lemma sum_le_single_of_nonpos {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → ℤ} (hf : ∀ x ∈ s, f x ≤ 0) {a : α} (ha : a ∈ s) :
    ∑ x ∈ s, f x ≤ f a := by
  have h := Finset.single_le_sum (f := fun x => -f x) (fun x hx => by linarith [hf x hx]) ha
  rw [Finset.sum_neg_distrib] at h
  linarith

private def targetCount (n : ℕ) : ℤ :=
  ∑ y ∈ Finset.Icc 1 n, ∑ z ∈ Finset.Icc 1 n,
    if y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z) then (-1 : ℤ) ^ (y - 1) else 0

private lemma targetCount_eq_zero_iff (n : ℕ) (hn : 0 < n) :
    targetCount n = 0 ↔ n % 4 = 2 ∧ ¬ represented n := by
  by_cases hnodd : n % 2 = 1
  · have hge : 1 ≤ targetCount n := by
      unfold targetCount
      have hnonneg : ∀ y ∈ Finset.Icc 1 n,
          0 ≤ ∑ z ∈ Finset.Icc 1 n,
            if y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z) then (-1 : ℤ) ^ (y - 1) else 0 := by
        intro y _
        refine Finset.sum_nonneg fun z _ => ?_
        split_ifs with h
        · rcases h with ⟨hpar, hle, q, hq⟩
          have hyodd : y % 2 = 1 := by
            by_contra hy
            have hy0 : y % 2 = 0 := by omega
            have hz0 : z % 2 = 0 := by omega
            have h2yz : 2 ∣ y * z := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hy0) z
            have h2s : 2 ∣ y + z := by omega
            have h2n : 2 ∣ n := by
              have : n = y * z + (y + z) * q := by omega
              rw [this]
              exact dvd_add h2yz (dvd_mul_of_dvd_left h2s q)
            omega
          have hpow : (-1 : ℤ) ^ (y - 1) = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
          rw [hpow]; omega
        · omega
      have h1mem : 1 ∈ Finset.Icc 1 n := mem_Icc.mpr ⟨le_refl 1, hn⟩
      have h1term : (1 : ℤ) ≤ ∑ z ∈ Finset.Icc 1 n,
          if 1 % 2 = z % 2 ∧ 1 * z ≤ n ∧ (1 + z) ∣ (n - 1 * z) then (-1 : ℤ) ^ (1 - 1) else 0 := by
        have hzn : n ∈ Finset.Icc 1 n := mem_Icc.mpr ⟨hn, le_refl n⟩
        have hsingle : (1 : ℤ) =
            (if 1 % 2 = n % 2 ∧ 1 * n ≤ n ∧ (1 + n) ∣ (n - 1 * n) then (-1 : ℤ) ^ (1 - 1) else 0) := by
          simp [hnodd]
        calc
          (1 : ℤ) = if 1 % 2 = n % 2 ∧ 1 * n ≤ n ∧ (1 + n) ∣ (n - 1 * n) then (-1 : ℤ) ^ (1 - 1) else 0 := hsingle
          _ ≤ ∑ z ∈ Finset.Icc 1 n,
                if 1 % 2 = z % 2 ∧ 1 * z ≤ n ∧ (1 + z) ∣ (n - 1 * z) then (-1 : ℤ) ^ (1 - 1) else 0 := by
            refine Finset.single_le_sum (f := fun z =>
                if 1 % 2 = z % 2 ∧ 1 * z ≤ n ∧ (1 + z) ∣ (n - 1 * z) then (-1 : ℤ) ^ (1 - 1) else 0) ?_ hzn
            intro z _
            split_ifs <;> simp
      exact h1term.trans (Finset.single_le_sum hnonneg h1mem)
    constructor
    · intro hz; omega
    · intro h; omega
  · have hneven : n % 2 = 0 := by omega
    have hnonpos_inner : ∀ y ∈ Finset.Icc 1 n, ∀ z ∈ Finset.Icc 1 n,
        (if y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z) then (-1 : ℤ) ^ (y - 1) else 0) ≤ 0 := by
      intro y hy z _
      have hy1 : 1 ≤ y := (mem_Icc.mp hy).1
      split_ifs with h
      · rcases h with ⟨hpar, hle, q, hq⟩
        have hyeven : y % 2 = 0 := by
          by_contra hyo
          have hy1' : y % 2 = 1 := by omega
          have hz1' : z % 2 = 1 := by omega
          have hyz : (y * z) % 2 = 1 := by rw [Nat.mul_mod, hy1', hz1']
          have hsum2 : (y + z) % 2 = 0 := by omega
          have hnq : n = y * z + (y + z) * q := by omega
          have : n % 2 = 1 := by
            rw [hnq, Nat.add_mod, hyz, Nat.mul_mod, hsum2]; simp
          omega
        have hpow : (-1 : ℤ) ^ (y - 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        rw [hpow]; omega
      · omega
    have hnonpos_outer : ∀ y ∈ Finset.Icc 1 n,
        (∑ z ∈ Finset.Icc 1 n,
          if y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z) then (-1 : ℤ) ^ (y - 1) else 0) ≤ 0 := by
      intro y hy
      exact Finset.sum_nonpos fun z hz => hnonpos_inner y hy z hz
    by_cases h4 : n % 4 = 0
    · have hle : targetCount n ≤ -1 := by
        unfold targetCount
        have h2mem : 2 ∈ Finset.Icc 1 n := mem_Icc.mpr ⟨by omega, by omega⟩
        have hhalfmem : n / 2 ∈ Finset.Icc 1 n := mem_Icc.mpr ⟨by omega, by omega⟩
        have h2le : (∑ z ∈ Finset.Icc 1 n,
            if 2 % 2 = z % 2 ∧ 2 * z ≤ n ∧ (2 + z) ∣ (n - 2 * z) then (-1 : ℤ) ^ (2 - 1) else 0) ≤ -1 := by
          have hsingle : (-1 : ℤ) =
              (if 2 % 2 = (n / 2) % 2 ∧ 2 * (n / 2) ≤ n ∧ (2 + n / 2) ∣ (n - 2 * (n / 2))
               then (-1 : ℤ) ^ (2 - 1) else 0) := by
            have hcond : 2 % 2 = (n / 2) % 2 ∧ 2 * (n / 2) ≤ n ∧ (2 + n / 2) ∣ (n - 2 * (n / 2)) := by
              refine ⟨by omega, by omega, ?_⟩
              have : n - 2 * (n / 2) = 0 := by omega
              rw [this]; exact dvd_zero _
            simp [hcond]
          calc
            (∑ z ∈ Finset.Icc 1 n,
                if 2 % 2 = z % 2 ∧ 2 * z ≤ n ∧ (2 + z) ∣ (n - 2 * z) then (-1 : ℤ) ^ (2 - 1) else 0)
                ≤ (if 2 % 2 = (n / 2) % 2 ∧ 2 * (n / 2) ≤ n ∧ (2 + n / 2) ∣ (n - 2 * (n / 2))
                   then (-1 : ℤ) ^ (2 - 1) else 0) :=
              sum_le_single_of_nonpos (fun z hz => hnonpos_inner 2 h2mem z hz) hhalfmem
            _ = -1 := hsingle.symm
        exact (sum_le_single_of_nonpos hnonpos_outer h2mem).trans h2le
      constructor
      · intro hz; omega
      · intro h; omega
    · have hmod4 : n % 4 = 2 := by omega
      have hzero_iff_all : targetCount n = 0 ↔
          ∀ y ∈ Finset.Icc 1 n, ∀ z ∈ Finset.Icc 1 n,
            ¬ (y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z)) := by
        unfold targetCount
        rw [Finset.sum_eq_zero_iff_of_nonpos hnonpos_outer]
        constructor
        · intro hall y hy z hz hcond
          have hy0 := hall y hy
          rw [Finset.sum_eq_zero_iff_of_nonpos (fun z' hz' => hnonpos_inner y hy z' hz')] at hy0
          have hz0 := hy0 z hz
          simp only [hcond] at hz0
          rcases neg_one_pow_eq_or ℤ (y - 1) with hpow | hpow <;> rw [hpow] at hz0 <;> norm_num at hz0
        · intro hall y hy
          refine Finset.sum_eq_zero fun z hz => ?_
          simp [hall y hy z hz]
      rw [hzero_iff_all]
      simp only [hmod4, true_and]
      constructor
      · intro hall ⟨x, y, z, hx, hy, hz, hxyz⟩
        have hpar : (x % 2 = 0 ∧ y % 2 = 0) ∨ (y % 2 = 0 ∧ z % 2 = 0) ∨ (z % 2 = 0 ∧ x % 2 = 0) := by
          have hmod2 : (x * y + y * z + z * x) % 2 = 0 := by omega
          by_cases hx2 : x % 2 = 0 <;> by_cases hy2 : y % 2 = 0 <;> by_cases hz2 : z % 2 = 0
          · exact Or.inl ⟨hx2, hy2⟩
          · exact Or.inl ⟨hx2, hy2⟩
          · exact Or.inr (Or.inr ⟨hz2, hx2⟩)
          · have hy1 : y % 2 = 1 := by omega
            have hz1 : z % 2 = 1 := by omega
            have h1 : (y * z) % 2 = 1 := by rw [Nat.mul_mod, hy1, hz1]
            have h2 : (x * y) % 2 = 0 := by rw [Nat.mul_mod, hx2]; simp
            have h3 : (z * x) % 2 = 0 := by rw [Nat.mul_mod, hx2]; simp
            omega
          · exact Or.inr (Or.inl ⟨hy2, hz2⟩)
          · have hx1 : x % 2 = 1 := by omega
            have hz1 : z % 2 = 1 := by omega
            have h1 : (z * x) % 2 = 1 := by rw [Nat.mul_mod, hz1, hx1]
            have h2 : (x * y) % 2 = 0 := by rw [Nat.mul_mod, hy2]; simp
            have h3 : (y * z) % 2 = 0 := by rw [Nat.mul_mod, hy2]; simp
            omega
          · have hx1 : x % 2 = 1 := by omega
            have hy1 : y % 2 = 1 := by omega
            have h1 : (x * y) % 2 = 1 := by rw [Nat.mul_mod, hx1, hy1]
            have h2 : (y * z) % 2 = 0 := by rw [Nat.mul_mod, hz2]; simp
            have h3 : (z * x) % 2 = 0 := by rw [Nat.mul_mod, hz2]; simp
            omega
          · have hx1 : x % 2 = 1 := by omega
            have hy1 : y % 2 = 1 := by omega
            have hz1 : z % 2 = 1 := by omega
            have h1 : (x * y) % 2 = 1 := by rw [Nat.mul_mod, hx1, hy1]
            have h2 : (y * z) % 2 = 1 := by rw [Nat.mul_mod, hy1, hz1]
            have h3 : (z * x) % 2 = 1 := by rw [Nat.mul_mod, hz1, hx1]
            omega
        rcases hpar with ⟨hx2, hy2⟩ | ⟨hy2, hz2⟩ | ⟨hz2, hx2⟩
        · refine hall x (mem_Icc.mpr ⟨hx, by nlinarith⟩) y (mem_Icc.mpr ⟨hy, by nlinarith⟩)
            ⟨by omega, by nlinarith, ⟨z, ?_⟩⟩
          have hsub : n - x * y = y * z + z * x := by omega
          rw [hsub]; ring
        · refine hall y (mem_Icc.mpr ⟨hy, by nlinarith⟩) z (mem_Icc.mpr ⟨hz, by nlinarith⟩)
            ⟨by omega, by nlinarith, ⟨x, ?_⟩⟩
          have hsub : n - y * z = x * y + z * x := by omega
          rw [hsub]; ring
        · refine hall z (mem_Icc.mpr ⟨hz, by nlinarith⟩) x (mem_Icc.mpr ⟨hx, by nlinarith⟩)
            ⟨by omega, by nlinarith, ⟨y, ?_⟩⟩
          have hsub : n - z * x = x * y + y * z := by omega
          rw [hsub]; ring
      · intro hnot y hy z hz ⟨hpar, hle, q, hq⟩
        have hy1 : 1 ≤ y := (mem_Icc.mp hy).1
        have hz1 : 1 ≤ z := (mem_Icc.mp hz).1
        have hyeven : y % 2 = 0 := by
          by_contra hyo
          have hy1' : y % 2 = 1 := by omega
          have hz1' : z % 2 = 1 := by omega
          have hyz : (y * z) % 2 = 1 := by rw [Nat.mul_mod, hy1', hz1']
          have hsum2 : (y + z) % 2 = 0 := by omega
          have hnq : n = y * z + (y + z) * q := by omega
          have : n % 2 = 1 := by rw [hnq, Nat.add_mod, hyz, Nat.mul_mod, hsum2]; simp
          omega
        have hzeven : z % 2 = 0 := by omega
        have h4yz : 4 ∣ y * z := by
          obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hyeven
          obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hzeven
          exact ⟨a * b, by rw [ha, hb]; ring⟩
        have hqpos : 0 < q := by
          by_contra hq0
          have hqeq : q = 0 := by omega
          have hneq : n = y * z := by rw [hqeq, mul_zero] at hq; omega
          obtain ⟨c, hc⟩ := h4yz
          omega
        refine hnot ⟨q, y, z, hqpos, hy1, hz1, ?_⟩
        have hnq : n = y * z + (y + z) * q := by omega
        rw [hnq]; ring

private theorem columns_of_rank (n : ℕ) (hn : 0 < n) :
    2 * oddColumnSum n = (n.divisors.card : ℤ) + PowerSeries.coeff n
      (∑ j ∈ Finset.Icc 1 n, (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
        (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) := by
  have h := two_mul_oddColumnSum n hn
  rw [coeff_gPS_neg_one_zero n hn] at h
  linarith

private def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun (y,z) =>
    y % 2 = z % 2 ∧ y*z ≤ n ∧ (y+z) ∣ (n-y*z)

private noncomputable def cone (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc 1 (n : ℤ)) ×ˢ (Icc (-(n : ℤ)) (n : ℤ))).filter fun (m,b) =>
    -m < b ∧ b < m ∧ m^2-b^2 ≤ n ∧ 2*m ∣ (n : ℤ) - (m^2-b^2)

private def center (p : ℕ × ℕ) : ℤ × ℤ :=
  (((p.1 : ℤ) + p.2) / 2, ((p.1 : ℤ) - p.2) / 2)

private def sides (p : ℤ × ℤ) : ℕ × ℕ :=
  ((p.1 + p.2).toNat, (p.1 - p.2).toNat)

private theorem mem_pairs_iff (n y z : ℕ) :
    (y,z) ∈ pairs n ↔ 0 < y ∧ 0 < z ∧ y % 2 = z % 2 ∧
      ∃ x : ℕ, n = y*z + (y+z)*x := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨_, hp, hle, x, hx⟩
    exact ⟨by omega, by omega, hp, x, by omega⟩
  · rintro ⟨hy,hz,hp,x,hx⟩
    have hle : y*z ≤ n := by omega
    have hy' : y ≤ y*z := Nat.le_mul_of_pos_right _ hz
    have hz' : z ≤ y*z := Nat.le_mul_of_pos_left _ hy
    exact ⟨⟨⟨hy, by omega⟩, hz, by omega⟩, hp, hle, x, by omega⟩

private theorem center_in_cone {n y z : ℕ} (h : (y,z) ∈ pairs n) :
    center (y,z) ∈ cone n := by
  obtain ⟨hy,hz,hp,x,hx⟩ := (mem_pairs_iff n y z).mp h
  have hy' : y ≤ n := le_trans (Nat.le_mul_of_pos_right _ hz) (by omega : y*z ≤ n)
  have hz' : z ≤ n := le_trans (Nat.le_mul_of_pos_left _ hy) (by omega : y*z ≤ n)
  set m : ℤ := ((y : ℤ) + z) / 2 with hm
  set b : ℤ := ((y : ℤ) - z) / 2 with hb
  have hplus : m+b = y := by omega
  have hminus : m-b = z := by omega
  have hdegree : (n : ℤ) = m^2-b^2 + 2*m*x := by
    have hx' : (n : ℤ) = (y : ℤ)*z + ((y : ℤ)+z)*x := by exact_mod_cast hx
    rw [← hplus, ← hminus] at hx'
    linear_combination hx'
  change (m,b) ∈ cone n
  simp only [cone, mem_filter, mem_product, mem_Icc]
  refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, ?_, x, ?_⟩
  · have : 0 ≤ 2*m*(x : ℤ) := mul_nonneg (by omega) (by positivity)
    omega
  · linarith

private theorem sides_in_pairs {n : ℕ} {m b : ℤ} (h : (m,b) ∈ cone n) :
    sides (m,b) ∈ pairs n := by
  simp only [cone, mem_filter, mem_product, mem_Icc] at h
  obtain ⟨⟨⟨hm,_⟩,_⟩, hlo,hhi,hle,x,hx⟩ := h
  have hx0 : 0 ≤ x := by
    by_contra! hneg
    have := mul_neg_of_pos_of_neg (by omega : 0 < 2*m) hneg
    omega
  apply (mem_pairs_iff _ _ _).mpr
  dsimp [sides]
  refine ⟨by omega, by omega, by omega, x.toNat, ?_⟩
  zify
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ m+b), Int.toNat_of_nonneg (by omega : 0 ≤ m-b),
    Int.toNat_of_nonneg hx0]
  linear_combination hx

private theorem count_cone (n : ℕ) :
    (∑ p ∈ pairs n, (-1 : ℤ) ^ (p.1 - 1)) =
      ∑ p ∈ cone n, (-1 : ℤ) ^ ((p.1 + p.2).toNat - 1) := by
  apply Finset.sum_nbij' center sides
  · rintro ⟨y,z⟩ h
    exact center_in_cone h
  · rintro ⟨m,b⟩ h
    exact sides_in_pairs h
  · rintro ⟨y,z⟩ h
    obtain ⟨_,_,hp,_⟩ := (mem_pairs_iff _ _ _).mp h
    apply Prod.ext <;> dsimp [sides,center] <;> omega
  · rintro ⟨m,b⟩ h
    simp only [cone, mem_filter, mem_product, mem_Icc] at h
    apply Prod.ext <;> dsimp [sides,center] <;> omega
  · rintro ⟨y,z⟩ h
    obtain ⟨_,_,hp,_⟩ := (mem_pairs_iff _ _ _).mp h
    dsimp [center]
    congr 1; omega

/-- The middle coefficient of the reduced form is 2*b. -/
private theorem represented_iff_reduced (n : ℕ) :
    represented n ↔ ∃ a b c : ℕ, 0 < b ∧ 2*b ≤ a ∧ a ≤ c ∧ n+b*b = a*c := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hn⟩
    have mk (b u v : ℕ) (hb : 0 < b) (hu : b ≤ u) (hv : u ≤ v)
        (he : n = b*u+u*v+v*b) :
        ∃ a b c : ℕ, 0 < b ∧ 2*b ≤ a ∧ a ≤ c ∧ n+b*b = a*c := by
      exact ⟨b+u,b,b+v,hb,by omega,by omega,by rw [he]; ring⟩
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · exact mk x y z hx hxy hyz hn
      · rcases le_total x z with hxz | hzx
        · exact mk x z y hx hxz hzy (by rw [hn]; ring)
        · exact mk z x y hz hzx hxy (by rw [hn]; ring)
    · rcases le_total x z with hxz | hzx
      · exact mk y x z hy hyx hxz (by rw [hn]; ring)
      · rcases le_total y z with hyz | hzy
        · exact mk y z x hy hyz hzx (by rw [hn]; ring)
        · exact mk z y x hz hzy hyx (by rw [hn]; ring)
  · rintro ⟨a,b,c,hb,ha,hc,hn⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ a)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ c)
    exact ⟨b,u,v,hb,by omega,by omega,by nlinarith only [hn]⟩

private theorem square_mod_four (a : ℕ) : a*a % 4 = 0 ∨ a*a % 4 = 1 := by
  rw [Nat.mul_mod]
  have h := Nat.mod_lt a (by decide : 0 < 4)
  interval_cases a % 4 <;> decide

private theorem represented_two_mod_four (n : ℕ) (hn : n % 4 = 2) :
    represented n ↔ ∃ a b c : ℕ, 0 < b ∧ 2*b < a ∧ a < c ∧ n+b*b = a*c := by
  rw [represented_iff_reduced]
  constructor
  · rintro ⟨a,b,c,hb,hba,hac,he⟩
    have hs := square_mod_four b
    have hne : a ≠ c := by
      rintro rfl
      have ht := square_mod_four a
      omega
    have hne' : 2*b ≠ a := by
      rintro rfl
      rw [Nat.mul_assoc] at he
      rcases Nat.even_or_odd b with ⟨k,hk⟩ | ⟨k,hk⟩
      · have h4 : 4 ∣ b*b := ⟨k*k, by rw [hk]; ring⟩
        have h4' : 4 ∣ 2*(b*c) := ⟨k*c, by rw [hk]; ring⟩
        have := Nat.mod_eq_zero_of_dvd h4
        have := Nat.mod_eq_zero_of_dvd h4'
        omega
      · have hodd : Odd (b*b) := (show Odd b from ⟨k,hk⟩).mul (show Odd b from ⟨k,hk⟩)
        obtain ⟨j,hj⟩ := hodd
        omega
    exact ⟨a,b,c,hb,by omega,by omega,he⟩
  · rintro ⟨a,b,c,hb,ha,hc,he⟩
    exact ⟨a,b,c,hb,ha.le,hc.le,he⟩

private theorem targetCount_as_cone (n : ℕ) :
    targetCount n = ∑ p ∈ cone n, (-1 : ℤ) ^ ((p.1 + p.2).toNat - 1) := by
  rw [← count_cone, pairs, Finset.sum_filter, Finset.sum_product]
  rfl

private theorem degree_bounds {m b : ℤ} (hb : -m < b ∧ b < m) :
    m ≤ m^2-b^2 ∧ 0 ≤ m^2-b^2 := by
  have h₁ := mul_nonneg (by omega : 0 ≤ m+b-1) (by omega : 0 ≤ m-b)
  have h₂ := mul_nonneg (by omega : 0 ≤ m-b-1) (by omega : 0 ≤ m+b)
  constructor <;> nlinarith

private noncomputable def coneShape (N : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc 1 (N : ℤ)) ×ˢ (Icc (-(N : ℤ)) (N : ℤ))).filter fun (m,b) => -m < b ∧ b < m

private noncomputable def coneSeries (N : ℕ) : PowerSeries ℤ :=
  ∑ p ∈ coneShape N, PowerSeries.C ((-1 : ℤ)^((p.1+p.2).toNat-1)) *
    ((PowerSeries.X : PowerSeries ℤ)^((p.1^2-p.2^2).toNat) * invOneSub 1 (2*p.1).toNat)

private theorem coeff_cone_term (n : ℕ) (m b : ℤ) (hb : -m < b ∧ b < m) :
    PowerSeries.coeff n (PowerSeries.C ((-1 : ℤ)^((m+b).toNat-1)) *
      ((PowerSeries.X : PowerSeries ℤ)^((m^2-b^2).toNat)*invOneSub 1 (2*m).toNat)) =
      if m^2-b^2 ≤ (n : ℤ) ∧ 2*m ∣ (n : ℤ)-(m^2-b^2) then (-1 : ℤ)^((m+b).toNat-1) else 0 := by
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
  have hnonneg := (degree_bounds hb).2
  by_cases hdeg : m^2-b^2 ≤ (n : ℤ)
  · have hn : (m^2-b^2).toNat ≤ n := by omega
    rw [if_pos hn,coeff_invOneSub,one_pow]
    have hdvd : (2*m).toNat ∣ n-(m^2-b^2).toNat ↔ 2*m ∣ (n : ℤ)-(m^2-b^2) := by
      rw [← Int.natCast_dvd_natCast, Int.natCast_sub hn, Int.toNat_of_nonneg hnonneg,
        Int.toNat_of_nonneg (by omega : 0 ≤ 2*m)]
    by_cases h : 2*m ∣ (n : ℤ)-(m^2-b^2) <;> simp [hdvd,h,hdeg]
  · have hn : ¬ (m^2-b^2).toNat ≤ n := by omega
    simp [hn,hdeg]

private theorem coeff_coneSeries (n N : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (coneSeries N) = ∑ p ∈ cone n, (-1 : ℤ)^((p.1+p.2).toNat-1) := by
  rw [coneSeries,map_sum]
  have hset : (coneShape N).filter (fun p => p.1^2-p.2^2 ≤ (n : ℤ) ∧
      2*p.1 ∣ (n : ℤ)-(p.1^2-p.2^2)) = cone n := by
    ext ⟨m,b⟩
    simp only [coneShape,cone,mem_filter,mem_product,mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨hm,_⟩,_⟩,hb⟩,hdeg,hdvd⟩
      have hmle := (degree_bounds hb).1
      exact ⟨⟨⟨hm,by omega⟩,by omega,by omega⟩,hb.1,hb.2,hdeg,hdvd⟩
    · rintro ⟨⟨⟨hm,hm'⟩,hbl,hbu⟩,hb,hb',hdeg,hdvd⟩
      exact ⟨⟨⟨⟨hm,by omega⟩, by omega, by omega⟩,hb,hb'⟩,hdeg,hdvd⟩
  rw [← hset,sum_filter]
  refine sum_congr rfl ?_
  rintro ⟨m,b⟩ h
  exact coeff_cone_term n m b (mem_filter.mp h).2

private noncomputable abbrev jetIdeal (n : ℕ) : Ideal (PowerSeries ℤ) :=
  Ideal.span {(PowerSeries.X : PowerSeries ℤ)^(n+1)}

private noncomputable abbrev projectJet (n : ℕ) := Ideal.Quotient.mk (jetIdeal n)

private theorem jet_nil (n : ℕ) : (projectJet n PowerSeries.X)^(n+1) = 0 := by
  rw [← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem coeff_of_jet {n : ℕ} {a b : PowerSeries ℤ} (h : projectJet n a = projectJet n b) :
    PowerSeries.coeff n a = PowerSeries.coeff n b := by
  have he : a-b ∈ jetIdeal n := Ideal.Quotient.eq.mp h
  change a-b ∈ Ideal.span {(PowerSeries.X : PowerSeries ℤ)^(n+1)} at he
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at he
  simpa only [map_sub, sub_eq_zero] using he n (by omega)

private theorem cum_Icc {S : Type*} [CommMonoid S] (v : ℕ → S) (n : ℕ) :
    cumProd v n = ∏ i ∈ Icc 1 n, v i := by
  induction n with
  | zero => simp [cumProd]
  | succ n ih =>
    have hset : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i; simp only [mem_insert,mem_Icc]; omega
    rw [cumProd,prod_range_succ,← cumProd,ih,hset,prod_insert (by simp)]
    exact mul_comm _ _

private noncomputable def countSeries : PowerSeries ℤ := PowerSeries.mk fun j =>
  if j=0 then 1 else 4*targetCount j - 2*(j.divisors.card : ℤ)

private theorem coeff_rank_sum (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n (∑ j ∈ range (n+1), rankTerm (PowerSeries.X : PowerSeries ℤ) (invOneSub (-1)) j) =
      4*oddColumnSum n - 2*(n.divisors.card : ℤ) := by
  have hset : range (n+1) = insert 0 (Icc 1 n) := by
    ext i; simp only [mem_insert,mem_Icc,mem_range]; omega
  rw [hset,sum_insert (by simp)]
  have hr : rankTerm (PowerSeries.X : PowerSeries ℤ) (invOneSub (-1)) 0 = 1 := by simp [rankTerm]
  rw [hr,map_add,PowerSeries.coeff_one,if_neg (by omega : n ≠ 0),zero_add]
  have hterms : (∑ j ∈ Icc 1 n, rankTerm (PowerSeries.X : PowerSeries ℤ) (invOneSub (-1)) j) =
      (∑ j ∈ Icc 1 n, (PowerSeries.X : PowerSeries ℤ)^(j*(j+1)/2) *
        (∏ i ∈ Icc 1 j, invOneSub (-1) i)*invOneSub (-1) j) +
      (∑ j ∈ Icc 1 n, (PowerSeries.X : PowerSeries ℤ)^(j*(j+1)/2) *
        (∏ i ∈ Icc 1 j, invOneSub (-1) i)*invOneSub (-1) j) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hj0 := (mem_Icc.mp hj).1
    rw [rankTerm,if_neg (by omega),cum_Icc]
    ring
  rw [hterms,map_add]
  linarith [columns_of_rank n hn]

private noncomputable def divisorLambert (N : ℕ) : PowerSeries ℤ :=
  ∑ d ∈ Icc 1 N, (invOneSub 1 d - 1)

private theorem coeff_divisorLambert (n N : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (divisorLambert N) = (n.divisors.card : ℤ) := by
  rw [divisorLambert,map_sum]
  by_cases h : n=0
  · subst n
    simp only [map_sub, coeff_invOneSub, one_pow, dvd_zero, if_true, PowerSeries.coeff_one, sub_self, sum_const_zero]
    simp
  · have hn0 : 0 < n := by omega
    simp only [map_sub,coeff_invOneSub,one_pow,PowerSeries.coeff_one,if_neg h,sub_zero,sum_boole]
    have he : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      constructor
      · rintro ⟨_,hd⟩
        exact ⟨hd,h⟩
      · rintro ⟨hd,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn0, (Nat.le_of_dvd hn0 hd).trans hn⟩,hd⟩
    rw [he]

private theorem jet_count_from_cone (N : ℕ) :
    projectJet N countSeries = projectJet N (1 + 4*coneSeries N - 2*divisorLambert N) := by
  apply Ideal.Quotient.eq.mpr
  change _ ∈ Ideal.span {(PowerSeries.X : PowerSeries ℤ)^(N+1)}
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro n hn
  have hle := Nat.le_of_lt_succ hn
  have hc : PowerSeries.coeff n (coneSeries N) = targetCount n :=
    (coeff_coneSeries n N hle).trans (targetCount_as_cone n).symm
  have hfour (p : PowerSeries ℤ) : PowerSeries.coeff n (4*p) = 4*PowerSeries.coeff n p := by
    rw [show (4:PowerSeries ℤ)*p=(p+p)+(p+p) by ring]
    simp only [map_add]
    ring
  have htwo (p : PowerSeries ℤ) : PowerSeries.coeff n (2*p) = 2*PowerSeries.coeff n p := by
    simp [two_mul]
  rw [map_sub,map_sub,map_add,hfour,htwo,hc,coeff_divisorLambert n N hle,PowerSeries.coeff_one,
    countSeries, PowerSeries.coeff_mk]
  by_cases hz : n = 0
  · subst n
    have h0 : targetCount 0 = 0 := by simp [targetCount]
    simp [h0]
  · simp [hz]

/-- The count-side identity in degrees through n. -/
private def countLambertAt (n : ℕ) : Prop :=
  let f := projectJet n
  let U := fun j => f (invOneSub (-1) j)
  let V := fun j => f (invOneSub 1 j)
  cumProd U n * f (1+4*coneSeries n-2*divisorLambert n) =
    cumProd V n * ∑ j ∈ range (n+1), lambertTerm (f PowerSeries.X) U j

private theorem project_cone (n : ℕ) :
    projectJet n (coneSeries n) =
      naturalCone (projectJet n PowerSeries.X) (fun j => projectJet n (invOneSub 1 j)) n := by
  let f := projectJet n
  let q := f PowerSeries.X
  let v := fun j => f (invOneSub 1 j)
  simp only [coneSeries,map_sum,map_mul,map_pow,map_neg,map_one]
  unfold naturalCone coneBlock
  simp_rw [sum_mul]
  rw [sum_sigma']
  let forward := fun (p : ℤ × ℤ) => (⟨p.1.toNat-1,(p.1+p.2).toNat-1⟩ : (i : ℕ) × ℕ)
  let back := fun (p : (i : ℕ) × ℕ) => (((p.1+1:ℕ):ℤ), bIndex (p.1+1) p.2)
  apply sum_nbij' forward back
  · rintro ⟨m,b⟩ hp
    simp only [coneShape,mem_filter,mem_product,mem_Icc] at hp
    simp only [forward,mem_sigma,mem_range]
    omega
  · rintro ⟨i,k⟩ hp
    simp only [mem_sigma,mem_range] at hp
    simp only [back,bIndex,coneShape,mem_filter,mem_product,mem_Icc,Nat.cast_add,Nat.cast_one]
    omega
  · rintro ⟨m,b⟩ hp
    simp only [coneShape,mem_filter,mem_product,mem_Icc] at hp
    apply Prod.ext <;> dsimp [back,forward,bIndex] <;> omega
  · rintro ⟨i,k⟩ hp
    simp only [mem_sigma,mem_range] at hp
    dsimp [forward,back,bIndex]
    congr 1
    omega
  · rintro ⟨m,b⟩ hp
    simp only [coneShape,mem_filter,mem_product,mem_Icc] at hp
    let i := m.toNat-1
    let k := (m+b).toNat-1
    have hm : ((i+1:ℕ):ℤ)=m := by dsimp [i]; omega
    have hb : bIndex (i+1) k=b := by dsimp [bIndex,i,k]; omega
    have h2 : (2*m).toNat=2*(i+1) := by omega
    change (-1)^k*(q^((m^2-b^2).toNat)*v ((2*m).toNat)) =
      ((-1)^k*q^((((i+1:ℕ):ℤ)^2-(bIndex (i+1) k)^2).toNat))*v (2*(i+1))
    rw [hm,hb,h2,mul_assoc]

private theorem count_jet_formula (q : R) (v u : ℕ → R)
    (hv : ∀ j, 0<j → (1-q^j)*v j=1) (hu : ∀ j, 0<j → (1+q^j)*u j=1)
    (n : ℕ) (hN : q^(n+1)=0) :
    cumProd u n*(1+4*naturalCone q v n-2*altSum q v n) =
      cumProd v n * ∑ j ∈ range (n+1), lambertTerm q u j := by
  let N := n+1
  have h := theta_from_strips q (naturalCone q v N) v u hv hu N hN (cone_to_strips q v u hv hu N hN)
  have hblock : coneBlock q N=0 := by
    apply sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    have hb : -(N:ℤ)<bIndex N k ∧ bIndex N k<N := by dsimp [bIndex]; omega
    have hd := (degree_bounds hb).1
    rw [pow_eq_zero_of_le (show N ≤ (((N:ℤ)^2-bIndex N k^2).toNat) by omega) hN,mul_zero]
  have hcone : naturalCone q v N=naturalCone q v n := by
    unfold naturalCone; rw [sum_range_succ,hblock,zero_mul,add_zero]
  have halt : altSum q v N=altSum q v n := by
    simp only [altSum,sum_pos,N,sum_range_succ,hN,zero_mul,add_zero]
  have hins (k : ℕ) (s : R) (w : ℕ → R) (hw : ∀ j, 0<j → (1+s*q^j)*w j=1) :
      allP q s k*cumProd w k=1 := by
    unfold allP cumProd
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    exact hw (i+1) (by omega)
  have hplus := hins n 1 u (fun j hj => by simpa using hu j hj)
  have hminus := hins n (-1) v (fun j hj => by simpa [sub_eq_add_neg] using hv j hj)
  have stable (s : R) : allP q s N=allP q s n := by simp [allP,N,prod_range_succ,hN]
  have hp := oddP_plus q v hv N hN
  rw [stable] at hp
  have hodd : oddP q N=cumProd u n := by
    linear_combination (cumProd u n)*hp-(oddP q N)*hplus
  have hlam : 1+8*(∑ d ∈ Ioc 0 N, thetaW q d*bTerm q u d) =
      ∑ j ∈ range (n+1), lambertTerm q u j := by
    rw [sum_pos,show (∑ i ∈ range N, thetaW q (i+1)*bTerm q u (i+1)) =
      ∑ i ∈ range n, thetaW q (i+1)*bTerm q u (i+1) by
        rw [sum_range_succ]; simp [bTerm,hN]]
    rw [sum_range_succ',mul_sum]
    have term (i : ℕ) : 8*(thetaW q (i+1)*bTerm q u (i+1))=lambertTerm q u (i+1) := by
      simp only [thetaW,bTerm,lambertTerm,Nat.succ_ne_zero,if_false]
      rw [show (i+1)*(i+1+1)=(i+1)*(i+1)+(i+1) by ring,pow_add]; ring
    simp_rw [term]
    simp [lambertTerm,add_comm]
  rw [hcone,halt,hlam,hodd,stable] at h
  linear_combination (cumProd v n)*h -
    ((cumProd u n)*(1+4*naturalCone q v n-2*altSum q v n))*hminus

private theorem prove_countLambert (n : ℕ) : countLambertAt n := by
  let f := projectJet n
  let q := f PowerSeries.X
  let v := fun j => f (invOneSub 1 j)
  let u := fun j => f (invOneSub (-1) j)
  have hv (j : ℕ) (hj : 0<j) : (1-q^j)*v j=1 := by
    simpa [q,v] using congrArg f (one_sub_mul_invOneSub 1 j hj)
  have hu (j : ℕ) (hj : 0<j) : (1+q^j)*u j=1 := by
    simpa [q,u] using congrArg f (one_sub_mul_invOneSub (-1) j hj)
  have div : f (divisorLambert n) = altSum q v n := by
    simp only [divisorLambert,map_sum,map_sub,map_one,altSum]
    have hs : Icc 1 n = Ioc 0 n := by ext j; simp only [mem_Icc,mem_Ioc]; omega
    rw [hs]
    apply sum_congr rfl
    intro j hj
    change v j-1=q^j*v j
    linear_combination hv j (mem_Ioc.mp hj).1
  change cumProd u n * f (1+4*coneSeries n-2*divisorLambert n) = _
  rw [map_sub,map_add,map_one,map_mul,map_mul,map_ofNat,map_ofNat,div,project_cone]
  exact count_jet_formula q v u hv hu n (jet_nil n)

private theorem criterion_of_countLambert (n : ℕ) (hn : 0 < n) (hc : countLambertAt n) :
    oddColumnSum n = 0 ↔ n % 4 = 2 ∧ ¬ represented n := by
  let f := projectJet n
  let U := fun j => f (invOneSub (-1) j)
  let V := fun j => f (invOneSub 1 j)
  have hp (j : ℕ) (hj : 0 < j) : (1-(PowerSeries.X : PowerSeries ℤ)^j)*invOneSub 1 j = 1 := by
    simpa using one_sub_mul_invOneSub 1 j hj
  have hm (j : ℕ) (hj : 0 < j) : (1+(PowerSeries.X : PowerSeries ℤ)^j)*invOneSub (-1) j = 1 := by
    simpa using one_sub_mul_invOneSub (-1) j hj
  have h := finite_rank_cutoff f PowerSeries.X (invOneSub 1) (invOneSub (-1)) hp hm n (jet_nil n)
  change cumProd U n * _ = cumProd V n * _ at h
  change cumProd U n * projectJet n (1+4*coneSeries n-2*divisorLambert n) = cumProd V n * _ at hc
  rw [← jet_count_from_cone] at hc
  have hunit : IsUnit (cumProd U n) := by
    apply cum_unit
    intro j hj
    have he := congrArg f (hm j hj)
    simp only [map_one,map_add,map_mul,map_pow] at he
    exact isUnit_iff_exists_inv'.mpr ⟨_,he⟩
  have hsum := hunit.mul_left_cancel (h.trans hc.symm)
  have hmap : f (∑ j ∈ range (n+1), rankTerm PowerSeries.X (invOneSub (-1)) j) =
      ∑ j ∈ range (n+1), rankTerm (f PowerSeries.X) U j := by
    simp only [rankTerm,cumProd,U,map_sum,apply_ite f,map_one,map_mul,map_pow,map_prod,map_ofNat]
  have hcoeff := coeff_of_jet (hmap.trans hsum)
  rw [coeff_rank_sum n hn,countSeries,PowerSeries.coeff_mk,if_neg (by omega)] at hcoeff
  have hnorm : oddColumnSum n = targetCount n := by omega
  rw [hnorm,targetCount_eq_zero_iff n hn]

end OMA.P_mo_501319_R1_H1

open OMA.P_mo_501319_R1_H1

theorem mo_501319_case1Proof : OMA.R_mo_501319_R1.H1 := by
  intro n hn
  apply criterion_of_countLambert n hn
  exact prove_countLambert n



/-!
Finiteness of the positive integers congruent to 2 modulo 4 that are not
representable by xy + yz + zx. The lower bound counts representations by
reduced forms of discriminant -4n and uses the Estermann-Siegel estimate.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8146a662632a1ef9bf08f170cb3c53294bc9a278/proofs/Erdos940.erdos_940.variants.three_powerful.R1.H2.R1.H1.lean (via LTS Wiki)
section ModSiegel

open Complex Real Filter Topology Finset BigOperators
open scoped ComplexOrder

namespace E940.Siegel

/-!
### Part 1: Abel summation and analytic continuation bounds for `LFunction χ`
-/

/-- Partial sums of a nontrivial Dirichlet character are bounded by its modulus. -/
lemma norm_char_partialSum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, χ k‖ ≤ (q : ℝ) := by
  have hqpos : 0 < q := NeZero.pos q
  have hzero : ∑ j : ZMod q, χ j = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hblock : ∀ m : ℕ, ∑ k ∈ Finset.Ico (m * q + 1) ((m + 1) * q + 1), χ k = 0 := by
    intro m
    have hmq : (m + 1) * q = m * q + q := by ring
    have hbij : ∑ k ∈ Finset.Ico (m * q + 1) ((m + 1) * q + 1), χ k =
        ∑ r ∈ Finset.range q, χ ((m * q + 1 + r : ℕ) : ZMod q) := by
      refine Finset.sum_bij (fun k _ => k - (m * q + 1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨m * q + 1 + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        congr 1; congr 1; omega
    rw [hbij]
    have hshift : ∑ r ∈ Finset.range q, χ ((m * q + 1 + r : ℕ) : ZMod q) =
        ∑ j : ZMod q, χ j := by
      have heq : (fun r : ℕ => χ ((m * q + 1 + r : ℕ) : ZMod q)) =
          (fun r : ℕ => χ ((r + 1 : ℕ) : ZMod q)) := by
        ext r; congr 1; push_cast; simp [add_comm]
      rw [heq, ← Finset.sum_coe_sort (Finset.range q)]
      refine Fintype.sum_equiv
        (Equiv.ofBijective (fun r : Finset.range q => ((r.1 + 1 : ℕ) : ZMod q)) ?_)
        _ _ (fun _ => rfl)
      constructor
      · intro a b hab
        have ha := Finset.mem_range.mp a.2
        have hb := Finset.mem_range.mp b.2
        have hmod : (a.1 + 1) % q = (b.1 + 1) % q :=
          (ZMod.natCast_eq_natCast_iff' (a.1 + 1) (b.1 + 1) q).mp hab
        apply Subtype.ext
        by_cases ha1 : a.1 + 1 = q
        · by_cases hb1 : b.1 + 1 = q
          · omega
          · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · by_cases hb1 : b.1 + 1 = q
          · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · intro z
        by_cases hz : z.val = 0
        · refine ⟨⟨q - 1, Finset.mem_range.mpr (by omega)⟩, ?_⟩
          dsimp only
          rw [show q - 1 + 1 = q by omega, ZMod.natCast_self]
          exact ((ZMod.val_eq_zero z).mp hz).symm
        · refine ⟨⟨z.val - 1, Finset.mem_range.mpr (by have := z.val_lt; omega)⟩, ?_⟩
          dsimp only
          rw [show z.val - 1 + 1 = z.val by omega, ZMod.natCast_zmod_val]
    rw [hshift, hzero]
  have hfull : ∀ M : ℕ, ∑ k ∈ Finset.Ico 1 (M * q + 1), χ k = 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hmq : (M + 1) * q = M * q + q := by ring
      have hsplit : Finset.Ico 1 ((M + 1) * q + 1) =
          Finset.Ico 1 (M * q + 1) ∪ Finset.Ico (M * q + 1) ((M + 1) * q + 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (M * q + 1) ((M + 1) * q + 1)),
        ih, hblock M, add_zero]
  set M := N / q with hMdef
  have hdiv : N = M * q + N % q := by
    rw [hMdef, mul_comm]
    exact (Nat.div_add_mod N q).symm
  have hmodlt : N % q < q := Nat.mod_lt N hqpos
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
  have hsplit : Finset.Ico 1 (N + 1) = Finset.Ico 1 (M * q + 1) ∪ Finset.Ico (M * q + 1) (N + 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hIcc, hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (M * q + 1) (N + 1)),
    hfull M, zero_add]
  calc ‖∑ k ∈ Finset.Ico (M * q + 1) (N + 1), χ k‖
      ≤ ∑ k ∈ Finset.Ico (M * q + 1) (N + 1), ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico (M * q + 1) (N + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = ((Finset.Ico (M * q + 1) (N + 1)).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast (show N + 1 - (M * q + 1) ≤ q by omega)

/-- Mean value bound on `((n+1):ℂ)^(-s) - ((n+2):ℂ)^(-s)`. -/
lemma norm_cpow_neg_sub_le (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hsne : -s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hdiff : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      HasDerivAt f ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    have h1 := hasDerivAt_ofReal_cpow_const (x := t) htpos.ne' (r := -s) hsne
    simpa [f, mul_comm] using h1
  have hbound : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    simp only [sub_re, neg_re, one_re]
    have hexp : -s.re - 1 = -(s.re + 1) := by ring
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ht.1 (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hdiff t ht).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.right_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
    (Set.left_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
  have h1 : f (n + 1 : ℝ) = ((n + 1 : ℕ) : ℂ) ^ (-s) := by simp [f]
  have h2 : f (n + 2 : ℝ) = ((n + 2 : ℕ) : ℂ) ^ (-s) := by simp [f]
  rw [h1, h2] at hmvt
  have hdist : ‖(n + 1 : ℝ) - (n + 2 : ℝ)‖ = 1 := by
    rw [show (n + 1 : ℝ) - (n + 2 : ℝ) = -1 by ring, norm_neg, norm_one]
  rw [hdist, mul_one] at hmvt
  exact hmvt

/-- Partial sums of `S(n+1) * ((n+1)^(-s) - (n+2)^(-s))` telescope to `∑ χ(k)/k^s`. -/
lemma abel_partial_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
      (∑ k ∈ Finset.Icc 1 N, χ k * ((k : ℂ) ^ (-s))) -
        (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-s)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    ring

/-- Helper: `∑ (n + 1 : ℝ)^(-p)` is summable for `p > 1`. -/
lemma summable_nat_add_one_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-p))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-p))) := by
    rw [Real.summable_nat_rpow]; linarith
  have h2 := (summable_nat_add_iff 1).mpr h1
  simpa [Nat.cast_add, Nat.cast_one] using h2

/-- Helper: telescoping sum `∑ (n + 1 + c)⁻¹ - (n + 2 + c)⁻¹ = (c + 1)⁻¹`. -/
lemma hasSum_inv_sub_inv_shift (c : ℕ) :
    HasSum (fun n : ℕ => (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹))) (((c + 1 : ℝ)⁻¹)) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹)) := fun n =>
    sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹)) =
      ((c + 1 : ℝ)⁻¹) - ((N + c + 1 : ℝ)⁻¹) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  simp_rw [hpart]
  have hlim : Tendsto (fun N : ℕ => ((N + c + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) + ((c : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    convert h1 using 1; ext N; ring
  simpa using tendsto_const_nhds.sub hlim

/-- The Abel-summed series equals `DirichletCharacter.LFunction χ s` for all `0 < s.re`. -/
lemma LFunction_eq_abel_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      ∑' n : ℕ, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 (n + 1), χ k
  let term : ℕ → ℂ → ℂ := fun n z => S n * (((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z))
  let g : ℂ → ℂ := fun z => ∑' n : ℕ, term n z
  have hterm_bound : ∀ (n : ℕ) (z : ℂ), 0 < z.re →
      ‖term n z‖ ≤ (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) := by
    intro n z hz
    dsimp only [term, S]
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n z hz
    calc ‖∑ k ∈ Finset.Icc 1 (n + 1), χ k‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)‖
        ≤ (q : ℝ) * (‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) := by ring
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUnif : TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N, term n z) g atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUopen]
    intro K hKU hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [tendstoUniformlyOn_empty]
    obtain ⟨z₀, hz₀K, hz₀min⟩ := hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
    obtain ⟨z₁, hz₁K, hz₁max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
    set δ := z₀.re
    have hδ : 0 < δ := hKU hz₀K
    set R := ‖z₁‖
    have hMsum : Summable (fun n : ℕ => (q : ℝ) * R * ((n + 1 : ℝ) ^ (-(δ + 1)))) :=
      (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
    refine tendstoUniformlyOn_tsum_nat hMsum fun n z hzK => ?_
    have hzδ : δ ≤ z.re := hz₀min hzK
    have hzR : ‖z‖ ≤ R := hz₁max hzK
    calc ‖term n z‖ ≤ (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) :=
          hterm_bound n z (lt_of_lt_of_le hδ hzδ)
      _ ≤ (q : ℝ) * R * ((n + 1 : ℝ) ^ (-(δ + 1))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hzR (by positivity))
            (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith))
            (by positivity) (by positivity)
  have hdiffN : ∀ N : ℕ, DifferentiableOn ℂ (fun z => ∑ n ∈ Finset.range N, term n z) U := by
    intro N
    refine DifferentiableOn.fun_sum fun n _ => ?_
    refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
    · intro z _
      have h1 : 0 < (((n + 1 : ℕ) : ℂ)).re := by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).differentiableWithinAt
    · intro z _
      have h2 : 0 < (((n + 2 : ℕ) : ℂ)).re := by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2)).differentiableWithinAt
  have hdiffg : DifferentiableOn ℂ g U :=
    hUnif.differentiableOn (Eventually.of_forall hdiffN) hUopen
  have heq_gt : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction χ z = g z := by
    intro z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hsumL : Summable (LSeries.term (fun n : ℕ => χ n) z) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
    have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), LSeries.term (fun n : ℕ => χ n) z k)
        atTop (𝓝 (LSeries (fun n : ℕ => χ n) z)) :=
      (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hsumG : Summable (fun n : ℕ => term n z) :=
      Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < z.re + 1)).mul_left ((q : ℝ) * ‖z‖))
        (fun n => hterm_bound n z (by linarith))
    have hrewrite : ∀ N : ℕ, ∑ n ∈ Finset.range N, term n z =
        (∑ k ∈ Finset.range (N + 1), LSeries.term (fun n : ℕ => χ n) z k) -
          (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-z)) := by
      intro N
      rw [abel_partial_sum χ z N]
      congr 1
      have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
      rw [LSeries.term_of_ne_zero hk0, cpow_neg, div_eq_mul_inv]
    have hrem : Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-z)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun N : ℕ => (q : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (-z.re)))
        (fun _ => norm_nonneg _) (fun N => ?_) ?_
      · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), neg_re]
        exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ N) (by positivity)
      · have hpow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-z.re)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < z.re)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using hpow.const_mul (q : ℝ)
    have hlimG' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term n z)
        atTop (𝓝 (LSeries (fun n : ℕ => χ n) z - 0)) := by
      simpa only [← hrewrite] using hlimL.sub hrem
    rw [sub_zero] at hlimG'
    exact tendsto_nhds_unique hlimG' hsumG.hasSum.tendsto_sum_nat
  have hUconn : IsPreconnected U := Convex.isPreconnected fun x hx y hy a b ha hb hab => by
    simp only [U, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases lt_or_eq_of_le ha with ha' | rfl <;> nlinarith
  have hAnL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUopen
  have hAng : AnalyticOnNhd ℂ g U := hdiffg.analyticOnNhd hUopen
  have hEqOn : Set.EqOn (DirichletCharacter.LFunction χ) g U := by
    refine hAnL.eqOn_of_preconnected_of_eventuallyEq hAng hUconn (show (2 : ℂ) ∈ U by simp [U]) ?_
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    exact heq_gt z hz
  exact hEqOn hs

/-- Elementary upper bound `∑' n : ℕ, (n + 1 : ℝ) ^ (-(3/2 : ℝ)) ≤ 3`. -/
lemma tsum_rpow_neg_three_halves_le :
    ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    summable_nat_add_one_rpow_neg (by norm_num)
  have hstep : ∀ n : ℕ, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      2 * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro n
    have ha : (0 : ℝ) < n + 1 := by positivity
    have hb : (0 : ℝ) < n + 2 := by positivity
    have hsq1 : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr ha
    have hsq2 : 0 < Real.sqrt (n + 2) := Real.sqrt_pos.mpr hb
    have hr1 : (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n + 1))⁻¹ := by
      rw [Real.rpow_neg ha.le, Real.sqrt_eq_rpow]
    have hr2 : (n + 2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n + 2))⁻¹ := by
      rw [Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
    have hr3 : (n + 2 : ℝ) ^ (-(3 / 2 : ℝ)) = ((n + 2) * Real.sqrt (n + 2))⁻¹ := by
      rw [Real.rpow_neg hb.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hb, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hr1, hr2, hr3]
    have hdiff : (Real.sqrt (n + 1))⁻¹ - (Real.sqrt (n + 2))⁻¹ =
        1 / (Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2))) := by
      have hsqdiff : Real.sqrt (n + 2) ^ 2 - Real.sqrt (n + 1) ^ 2 = 1 := by
        rw [Real.sq_sqrt hb.le, Real.sq_sqrt ha.le]; ring
      field_simp
      nlinarith [hsqdiff]
    rw [hdiff]
    have hle_sq : Real.sqrt (n + 1) ≤ Real.sqrt (n + 2) := Real.sqrt_le_sqrt (by linarith)
    have hden : Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) ≤
        2 * ((n + 2) * Real.sqrt (n + 2)) := by
      have hs2 : Real.sqrt (n + 2) * Real.sqrt (n + 2) = n + 2 := Real.mul_self_sqrt hb.le
      have hprod : Real.sqrt (n + 1) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) ≤ 2 * (n + 2) := by
        have hs1 : Real.sqrt (n + 1) * Real.sqrt (n + 1) = n + 1 := Real.mul_self_sqrt ha.le
        nlinarith [hle_sq, hs1, hs2]
      calc Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2))
          = Real.sqrt (n + 1) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) * Real.sqrt (n + 2) := by ring
        _ ≤ 2 * (n + 2) * Real.sqrt (n + 2) := mul_le_mul_of_nonneg_right hprod hsq2.le
        _ = 2 * ((n + 2) * Real.sqrt (n + 2)) := by ring
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
    intro N
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    have htele : ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        2 * (1 - ((N + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      calc ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ)))
          ≤ ∑ n ∈ Finset.range N, 2 * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
            Finset.sum_le_sum fun n _ => hstep n
        _ = 2 * ∑ n ∈ Finset.range N, ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [Finset.mul_sum]
        _ = 2 * (1 - ((N + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
            congr 1
            induction N with
            | zero => simp
            | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hnonneg : (0 : ℝ) ≤ (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hrew : ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
        ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) := by
      refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
    rw [hrew]; linarith
  exact le_of_tendsto ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)

/-- Explicit bound on `‖LFunction χ s‖` for `1/2 ≤ s.re`. -/
lemma norm_LFunction_le_of_re_ge_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 3 * (q : ℝ) * ‖s‖ := by
  rw [LFunction_eq_abel_tsum χ hχ (by linarith)]
  have hsum : Summable (fun n : ℕ => (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    (summable_nat_add_one_rpow_neg (by norm_num)).mul_left _
  have hbound : ∀ n : ℕ, ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro n
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n s (by linarith)
    have h3 : ((n + 1 : ℝ) ^ (-(s.re + 1))) ≤ ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    calc ‖∑ k ∈ Finset.Icc 1 (n + 1), χ k‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
        ≤ (q : ℝ) * (‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ (q : ℝ) * (‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) := by gcongr
      _ = (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
  have hnorm_sum : Summable (fun n : ℕ => ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum
  calc ‖∑' n : ℕ, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
          (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑' n : ℕ, ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
          (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
        hnorm_sum.tsum_le_tsum hbound hsum
    _ = (q : ℝ) * ‖s‖ * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := tsum_mul_left
    _ ≤ (q : ℝ) * ‖s‖ * 3 := mul_le_mul_of_nonneg_left tsum_rpow_neg_three_halves_le (by positivity)
    _ = 3 * (q : ℝ) * ‖s‖ := by ring

/-- Harmonic sum upper bound `∑_{k=1}^N 1/k ≤ 1 + log N`. -/
lemma harmonic_le_one_add_log (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hm : 0 < m + 1 := Nat.succ_pos m
      have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 := ih hm
      have hlog : ((m + 2 : ℝ)⁻¹) ≤ Real.log (m + 2 : ℝ) - Real.log (m + 1 : ℝ) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have hsub := Real.one_sub_inv_le_log_of_pos
          (div_pos (by positivity : (0 : ℝ) < m + 2) (by positivity : (0 : ℝ) < m + 1))
        have heq : 1 - ((m + 2 : ℝ) / (m + 1 : ℝ))⁻¹ = (m + 2 : ℝ)⁻¹ := by field_simp; ring
        linarith
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      rw [hcast1] at h1
      linarith

/-- Logarithmic upper bound `‖LFunction χ 1‖ ≤ 3 + log q`. -/
lemma norm_LFunction_one_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 3 + Real.log (q : ℝ) := by
  have hqpos : 0 < q := NeZero.pos q
  rw [LFunction_eq_abel_tsum χ hχ (by simp)]
  let f : ℕ → ℂ := fun n => (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
    (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))
  have hf_bound : ∀ n : ℕ, ‖f n‖ ≤ (q : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
    intro n
    dsimp only [f]
    rw [norm_mul]
    have hdiff : ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)) =
        ((((n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ : ℝ)) : ℂ) := by
      simp only [cpow_neg_one, ofReal_sub, ofReal_inv, ofReal_add, ofReal_natCast, ofReal_one,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      norm_num
    have hnn : 0 ≤ (n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
    rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ (n + 1)) hnn
  have htele0 : HasSum (fun n : ℕ => (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹))) 1 := by
    simpa using hasSum_inv_sub_inv_shift 0
  have hf_sum : Summable f := Summable.of_norm_bounded (htele0.summable.mul_left _) hf_bound
  rw [← hf_sum.sum_add_tsum_nat_add q]
  have hhead : ∑ n ∈ Finset.range q, f n =
      (∑ k ∈ Finset.Icc 1 q, χ k * ((k : ℂ) ^ (-(1 : ℂ)))) -
        (∑ k ∈ Finset.Icc 1 q, χ k) * (((q + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) :=
    abel_partial_sum χ 1 q
  have hhead_norm : ‖∑ n ∈ Finset.range q, f n‖ ≤ (1 + Real.log (q : ℝ)) + 1 := by
    rw [hhead]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ k ∈ Finset.Icc 1 q, χ k * ((k : ℂ) ^ (-(1 : ℂ)))‖
          ≤ ∑ k ∈ Finset.Icc 1 q, ‖χ k * ((k : ℂ) ^ (-(1 : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 q, ((k : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, cpow_neg_one, norm_inv, Complex.norm_natCast]
            exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
        _ ≤ 1 + Real.log (q : ℝ) := harmonic_le_one_add_log q hqpos
    · rw [norm_mul, cpow_neg_one, norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      calc ‖∑ k ∈ Finset.Icc 1 q, χ k‖ * ((q : ℝ) + 1)⁻¹
          ≤ (q : ℝ) * ((q : ℝ) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ q) (by positivity)
        _ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have htail_norm : ‖∑' n : ℕ, f (n + q)‖ ≤ 1 := by
    have hsum_shift : Summable (fun n : ℕ => f (n + q)) := (summable_nat_add_iff q).mpr hf_sum
    have htele_q := hasSum_inv_sub_inv_shift q
    have hbound_q : ∀ n : ℕ, ‖f (n + q)‖ ≤ (q : ℝ) * (((n + q + 1 : ℝ)⁻¹) - ((n + q + 2 : ℝ)⁻¹)) := by
      intro n
      have h := hf_bound (n + q)
      have he1 : ((n + q : ℕ) : ℝ) + 1 = (n : ℝ) + (q : ℝ) + 1 := by push_cast; ring
      have he2 : ((n + q : ℕ) : ℝ) + 2 = (n : ℝ) + (q : ℝ) + 2 := by push_cast; ring
      rwa [he1, he2] at h
    calc ‖∑' n : ℕ, f (n + q)‖
        ≤ ∑' n : ℕ, ‖f (n + q)‖ := norm_tsum_le_tsum_norm hsum_shift.norm
      _ ≤ ∑' n : ℕ, (q : ℝ) * (((n + q + 1 : ℝ)⁻¹) - ((n + q + 2 : ℝ)⁻¹)) :=
          hsum_shift.norm.tsum_le_tsum hbound_q (htele_q.summable.mul_left _)
      _ = (q : ℝ) * ((q + 1 : ℝ)⁻¹) := by rw [tsum_mul_left, htele_q.tsum_eq]
      _ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  calc ‖(∑ n ∈ Finset.range q, f n) + ∑' n : ℕ, f (n + q)‖
      ≤ ‖∑ n ∈ Finset.range q, f n‖ + ‖∑' n : ℕ, f (n + q)‖ := norm_add_le _ _
    _ ≤ ((1 + Real.log (q : ℝ)) + 1) + 1 := add_le_add hhead_norm htail_norm
    _ = 3 + Real.log (q : ℝ) := by ring

/-- Real characters take values in `{-1, 0, 1}` (in particular real values). -/
lemma real_char_im_eq_zero {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (k : ZMod q) :
    (χ k).im = 0 ∧ ((χ k).re = 0 ∨ (χ k).re = 1 ∨ (χ k).re = -1) := by
  have hsq : χ k ^ 2 = 0 ∨ χ k ^ 2 = 1 := by
    by_cases hu : IsUnit k
    · right
      have h1 : (χ ^ 2) k = (1 : DirichletCharacter ℂ q) k := congrFun (congrArg DFunLike.coe hχ2) k
      rw [MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0), MulChar.one_apply hu] at h1
      exact h1
    · left
      rw [MulChar.map_nonunit χ hu]; simp
  rcases hsq with h0 | h1
  · have hz : χ k = 0 := sq_eq_zero_iff.mp h0
    simp [hz]
  · rcases sq_eq_one_iff.mp h1 with h | h <;> simp [h]

/-- For a real nontrivial character `χ`, `LFunction χ x` is real for real `x > 0`. -/
lemma LFunction_im_eq_zero_of_real {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 := by
  rw [LFunction_eq_abel_tsum χ hχ (by simpa using hx)]
  have hterm : ∀ n : ℕ, (((∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ))))).im = 0 := by
    intro n
    have hS : (∑ k ∈ Finset.Icc 1 (n + 1), χ k).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun k _ => (real_char_im_eq_zero hχ2 _).1
    have hc1 : (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ))).im = 0 := by
      rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity), ofReal_im]
    have hc2 : (((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ))).im = 0 := by
      rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity), ofReal_im]
    rw [Complex.mul_im, Complex.sub_im, hS, hc1, hc2]; ring
  have hsum : Summable (fun n : ℕ => (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ)))) := by
    refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < x + 1)).mul_left ((q : ℝ) * ‖(x : ℂ)‖)) ?_
    intro n
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n (x : ℂ) (by simpa using hx)
    simp only [ofReal_re] at h2
    calc _ ≤ (q : ℝ) * (‖(x : ℂ)‖ * ((n + 1 : ℝ) ^ (-(x + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [Complex.im_tsum hsum]
  simp_rw [hterm]
  simp

/-- `LFunction χ x` is strictly positive for real `x ≥ 1` when `χ` is real and nontrivial. -/
lemma LFunction_re_pos_of_one_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 ≤ x) :
    0 < (DirichletCharacter.LFunction χ (x : ℂ)).re := by
  have hpos3 : 0 < (DirichletCharacter.LFunction χ (3 : ℂ)).re := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num)]
    have hsum : Summable (LSeries.term (fun n : ℕ => χ n) 3) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by norm_num)
    rw [LSeries, ← hsum.sum_add_tsum_nat_add 2]
    have hhead : ∑ n ∈ Finset.range 2, LSeries.term (fun n : ℕ => χ n) 3 n = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, LSeries.term_zero, zero_add,
        LSeries.term_of_ne_zero one_ne_zero]
      simp
    rw [hhead, add_re, one_re]
    have htail : ‖∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ ≤ 1 / 2 := by
      have hshift : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ n) 3 (n + 2)) :=
        (summable_nat_add_iff 2).mpr hsum
      have htele0 : HasSum (fun n : ℕ => (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹))) 1 := by
        simpa using hasSum_inv_sub_inv_shift 0
      have hb : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ ≤
          (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
        intro n
        rw [LSeries.term_of_ne_zero (by omega), norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
        have h3 : ((3 : ℂ).re) = 3 := by norm_num
        rw [h3]
        have h1 : ‖χ (n + 2 : ℕ)‖ ≤ 1 := χ.norm_le_one _
        have h2 : ((n + 2 : ℕ) : ℝ) ^ (3 : ℝ) = ((n + 2 : ℝ) ^ 3) := by
          push_cast; exact Real.rpow_natCast _ 3
        rw [h2]
        have hstep : (1 : ℝ) / ((n + 2 : ℝ) ^ 3) ≤ (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
          have hsub : ((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹) = 1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
            field_simp; ring
          rw [hsub, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hcub : 2 * ((n + 1 : ℝ) * (n + 2)) ≤ (n + 2 : ℝ) ^ 3 := by
            have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
            have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            nlinarith
          linarith
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans hstep
      calc ‖∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖
          ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ := norm_tsum_le_tsum_norm hshift.norm
        _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) :=
            hshift.norm.tsum_le_tsum hb (htele0.summable.mul_left _)
        _ = (1 / 2 : ℝ) * ∑' n : ℕ, (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := tsum_mul_left
        _ = 1 / 2 := by rw [htele0.tsum_eq, mul_one]
    have hre_le : |(∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)).re| ≤ 1 / 2 :=
      (Complex.abs_re_le_norm _).trans htail
    linarith [(abs_le.mp hre_le).1]
  have hne : ∀ t : ℝ, 1 ≤ t → (DirichletCharacter.LFunction χ (t : ℂ)).re ≠ 0 := by
    intro t ht hzero
    have him : (DirichletCharacter.LFunction χ (t : ℂ)).im = 0 :=
      LFunction_im_eq_zero_of_real hχ hχ2 (by linarith)
    have h0 : DirichletCharacter.LFunction χ (t : ℂ) = 0 := Complex.ext hzero him
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ) (Or.inl hχ) (by simpa using ht) h0
  by_contra hle
  push Not at hle
  have hlt : (DirichletCharacter.LFunction χ (x : ℂ)).re < 0 := lt_of_le_of_ne hle (hne x hx)
  let g : ℝ → ℝ := fun t => (DirichletCharacter.LFunction χ (t : ℂ)).re
  have hcont : Continuous g :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  rcases le_total x 3 with hx3 | h3x
  · have h0mem : (0 : ℝ) ∈ Set.Icc (g x) (g 3) := ⟨hlt.le, hpos3.le⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hx3 hcont.continuousOn h0mem
    exact hne t (le_trans hx ht.1) hgt
  · have h0mem : (0 : ℝ) ∈ Set.Icc (g x) (g 3) := ⟨hlt.le, hpos3.le⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' h3x hcont.continuousOn h0mem
    exact hne t (by linarith [ht.1]) hgt

/-- `riemannZeta x` is real and negative for `0 < x < 1`. -/
lemma riemannZeta_neg_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (riemannZeta (x : ℂ)).im = 0 ∧ (riemannZeta (x : ℂ)).re < 0 := by
  let Φ : ZMod 2 → ℂ := fun j => if j = 0 then -1 else 1
  have hsumΦ : ∑ j : ZMod 2, Φ j = 0 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp [Φ]
  have hdiffΦ : Differentiable ℂ (ZMod.LFunction Φ) := fun s =>
    ZMod.differentiableAt_LFunction Φ s (Or.inr hsumΦ)
  have hrel : ∀ s : ℂ, 1 < s.re → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    intro s hs
    rw [ZMod.LFunction_eq_LSeries Φ hs, ← LSeries_one_eq_riemannZeta hs]
    have hsum1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
    have hterm_eq : ∀ n : ℕ, LSeries.term (fun k : ℕ => Φ k) s n =
        LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0) := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term_zero]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, Φ]
        by_cases h2 : 2 ∣ n
        · have hz : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr h2
          simp [h2, hz]; ring
        · have hz : (n : ZMod 2) ≠ 0 := fun h => h2 ((ZMod.natCast_eq_zero_iff n 2).mp h)
          simp [h2, hz]
    have heven_sum : ∑' n : ℕ, (if 2 ∣ n then LSeries.term 1 s n else 0) =
        (2 : ℂ) ^ (-s) * LSeries 1 s := by
      have heq : (∑' n : ℕ, if 2 ∣ n then LSeries.term 1 s n else 0) =
          ∑' m : ℕ, LSeries.term 1 s (2 * m) := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun m => 2 * m.1) ?_ ?_ ?_
        · intro a b hab; dsimp only at hab; exact Subtype.ext (by omega)
        · intro n hn
          simp only [Function.mem_support, ne_eq] at hn
          by_cases h2 : 2 ∣ n
          · obtain ⟨m, rfl⟩ := h2
            have hm : LSeries.term 1 s (2 * m) ≠ 0 := by
              simpa [dvd_mul_right] using hn
            exact ⟨⟨m, hm⟩, rfl⟩
          · simp [h2] at hn
        · intro m; simp [dvd_mul_right]
      rw [heq, LSeries, ← tsum_mul_left]
      congr 1; ext m
      by_cases hm : m = 0
      · subst hm; simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero hm]
        simp only [Pi.one_apply, Nat.cast_mul, Nat.cast_ofNat]
        have hcpow : ((2 : ℂ) * (m : ℂ)) ^ s = (2 : ℂ) ^ s * (m : ℂ) ^ s := by
          have := Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := (m : ℝ)) (by norm_num) (by positivity) (r := s)
          simpa using this
        rw [hcpow, cpow_neg]
        ring
    have hsum_if : Summable (fun n : ℕ => if 2 ∣ n then LSeries.term 1 s n else 0) :=
      Summable.of_norm_bounded hsum1.norm (fun n => by split_ifs <;> simp)
    rw [LSeries, show (fun n => LSeries.term (fun k : ℕ => Φ k) s n) =
        (fun n => LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0)) from funext hterm_eq,
      hsum1.tsum_sub (hsum_if.mul_left 2), tsum_mul_left, heven_sum]
    have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), cpow_one]
    rw [h2pow, LSeries]; ring
  have hrel_all : ∀ s : ℂ, s ≠ 1 → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    let U : Set ℂ := {s : ℂ | s ≠ 1}
    have hUopen : IsOpen U := isOpen_ne
    have hUconn : IsPreconnected U :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have hAn1 : AnalyticOnNhd ℂ (ZMod.LFunction Φ) U := hdiffΦ.differentiableOn.analyticOnNhd hUopen
    have hAn2 : AnalyticOnNhd ℂ (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro s hs
      have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s :=
        (differentiableAt_const 1).sub ((differentiableAt_const (2 : ℂ)).cpow
          ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by norm_num)))
      exact (h1.mul (differentiableAt_riemannZeta hs)).differentiableWithinAt
    have hEqOn : Set.EqOn (ZMod.LFunction Φ) (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2 hUconn (show (2 : ℂ) ≠ 1 by norm_num) ?_
      have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [hmem] with z hz
      exact hrel z hz
    exact fun s hs => hEqOn hs
  have heta_pos : (ZMod.LFunction Φ (x : ℂ)).im = 0 ∧ 0 < (ZMod.LFunction Φ (x : ℂ)).re := by
    let g : ℂ → ℂ := fun z => ∑' m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))
    let V : Set ℂ := {z : ℂ | 0 < z.re}
    have hVopen : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hterm_b : ∀ (m : ℕ) (z : ℂ), 0 < z.re →
        ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖ ≤
          ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := fun m z hz => by
      simpa [Nat.cast_add, Nat.cast_mul] using norm_cpow_neg_sub_le (2 * m) z hz
    have hUnif : TendstoLocallyUniformlyOn (fun N z => ∑ m ∈ Finset.range N,
        (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))) g atTop V := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hVopen]
      intro K hKV hKcomp
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp [tendstoUniformlyOn_empty]
      obtain ⟨z₀, hz₀K, hz₀min⟩ := hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨z₁, hz₁K, hz₁max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
      set δ := z₀.re
      have hδ : 0 < δ := hKV hz₀K
      have hMsum : Summable (fun m : ℕ => ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1)))) :=
        (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
      refine tendstoUniformlyOn_tsum_nat hMsum fun m z hzK => ?_
      calc ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖
          ≤ ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := hterm_b m z (lt_of_lt_of_le hδ (hz₀min hzK))
        _ ≤ ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1))) := by
            refine mul_le_mul (hz₁max hzK) ?_ (by positivity) (norm_nonneg _)
            calc ((2 * m + 1 : ℝ) ^ (-(z.re + 1)))
                ≤ ((2 * m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
                    (by have hle : z₀.re ≤ z.re := hz₀min hzK; dsimp only [δ]; linarith)
              _ ≤ ((m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hdiffg : DifferentiableOn ℂ g V := by
      refine hUnif.differentiableOn (Eventually.of_forall fun N => ?_) hVopen
      refine DifferentiableOn.fun_sum fun m _ => DifferentiableOn.sub ?_ ?_
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 1 : ℕ) : ℂ)).re))).differentiableWithinAt
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 2 : ℕ) : ℂ)).re))).differentiableWithinAt
    have heq_gt : ∀ z : ℂ, 1 < z.re → ZMod.LFunction Φ z = g z := by
      intro z hz
      rw [ZMod.LFunction_eq_LSeries Φ hz]
      have hsumL := ZMod.LSeriesSummable_of_one_lt_re Φ hz
      have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k)
          atTop (𝓝 (LSeries (fun n : ℕ => Φ n) z)) :=
        (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_atTop_mono (fun N => show N ≤ 2 * N + 1 by omega) tendsto_id)
      have hsumG : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < z.re + 1)).mul_left ‖z‖) ?_
        intro m
        refine (hterm_b m z (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hpair : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k =
          ∑ m ∈ Finset.range N, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        intro N
        induction N with
        | zero => simp [LSeries.term_zero]
        | succ N ih =>
          rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have h1 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1) = ((2 * N + 1 : ℕ) : ℂ) ^ (-z) := by
            rw [LSeries.term_of_ne_zero (by omega)]
            have hz1 : ((2 * N + 1 : ℕ) : ZMod 2) ≠ 0 := by
              rw [ne_eq, ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_neg hz1, cpow_neg, one_div]
          have h2 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1 + 1) = -((2 * N + 2 : ℕ) : ℂ) ^ (-z) := by
            rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega, LSeries.term_of_ne_zero (by omega)]
            have hz2 : ((2 * N + 2 : ℕ) : ZMod 2) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_pos hz2, cpow_neg, neg_div, one_div]
          rw [h1, h2]; ring
      simp_rw [hpair] at hlimL
      exact tendsto_nhds_unique hlimL hsumG.hasSum.tendsto_sum_nat
    have hVconn : IsPreconnected V := Convex.isPreconnected fun a ha b hb u v hu hv huv => by
      simp only [V, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at ha hb ⊢
      rcases lt_or_eq_of_le hu with hu' | rfl <;> nlinarith
    have hEqV : ZMod.LFunction Φ (x : ℂ) = g (x : ℂ) := by
      have hEqOn := (hdiffΦ.differentiableOn.analyticOnNhd hVopen).eqOn_of_preconnected_of_eventuallyEq
        (hdiffg.analyticOnNhd hVopen) hVconn (show (2 : ℂ) ∈ V by simp [V])
        (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
          fun z hz => heq_gt z hz)
      exact hEqOn (show (x : ℂ) ∈ V by simpa [V] using hx0)
    rw [hEqV]
    have hsumx : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) := by
      refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < x + 1)).mul_left ‖(x : ℂ)‖) ?_
      intro m
      refine (hterm_b m (x : ℂ) (by simpa using hx0)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simp only [ofReal_re]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hreal_m : ∀ m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) =
        ((((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x) : ℝ)) : ℂ) := by
      intro m
      rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity),
        ← ofReal_cpow (by positivity), ← ofReal_sub]
      push_cast; rfl
    have hre_pos_m : ∀ m : ℕ, 0 < ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
      intro m
      rw [sub_pos]
      exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
    constructor
    · rw [Complex.im_tsum hsumx]
      simp_rw [hreal_m, ofReal_im]
      simp
    · rw [Complex.re_tsum hsumx]
      have hsum_re : Summable (fun m : ℕ => ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x))) := by
        have := Complex.reCLM.summable hsumx
        simp_rw [Complex.reCLM_apply, hreal_m, ofReal_re] at this
        exact this
      have htsum : (∑' m : ℕ, ((((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ)))).re) =
          ∑' m : ℕ, ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
        congr 1; ext m; rw [hreal_m, ofReal_re]
      rw [htsum]
      exact hsum_re.tsum_pos (fun m => (hre_pos_m m).le) 0 (hre_pos_m 0)
  have hxne : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  have heq := hrel_all (x : ℂ) hxne
  have hfac : (1 - (2 : ℂ) ^ (1 - (x : ℂ))) = ((1 - (2 : ℝ) ^ (1 - x) : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ofReal_sub, ofReal_one]
  have hfac_neg : 1 - (2 : ℝ) ^ (1 - x) < 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - x) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  rw [hfac] at heq
  have him_eq := congrArg Complex.im heq
  have hre_eq := congrArg Complex.re heq
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_re, sub_zero] at him_eq hre_eq
  rw [heta_pos.1] at him_eq
  have hzim : (riemannZeta (x : ℂ)).im = 0 := by
    rcases mul_eq_zero.mp him_eq.symm with h | h
    · linarith
    · exact h
  have hzre : (riemannZeta (x : ℂ)).re < 0 := by nlinarith [heta_pos.2]
  exact ⟨hzim, hzre⟩

/-!
### Part 2: Estermann's Lemma and Siegel's Theorem
-/

/-- The entire function `z ↦ (z - 1) * riemannZeta z` updated to `1` at `z = 1`. -/
noncomputable def zetaTimesSubOne (z : ℂ) : ℂ :=
  Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1 z

lemma differentiable_zetaTimesSubOne : Differentiable ℂ zetaTimesSubOne := by
  have hcont : ContinuousAt zetaTimesSubOne 1 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hev : zetaTimesSubOne =ᶠ[𝓝[≠] (1 : ℂ)] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact Function.update_of_ne hw _ _
    have htend : Tendsto zetaTimesSubOne (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
      riemannZeta_residue_one.congr' hev.symm
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ, hδ, hball⟩ := htend ε hε
    refine ⟨δ, hδ, fun w hw => ?_⟩
    rw [show zetaTimesSubOne 1 = 1 from Function.update_self 1 1 _]
    by_cases h1 : w = 1
    · subst h1; simp [zetaTimesSubOne, hε]
    · exact hball h1 hw
  have hdiff_ne : DifferentiableOn ℂ zetaTimesSubOne (Set.univ \ {1}) := by
    intro z hz
    have hne : z ≠ 1 := by simpa using hz.2
    have hev : zetaTimesSubOne =ᶠ[𝓝 z] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      exact Function.update_of_ne hw _ _
    have hd : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) z :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hne)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hdiffOn : DifferentiableOn ℂ zetaTimesSubOne Set.univ :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp ⟨hdiff_ne, hcont⟩
  exact differentiableOn_univ.mp hdiffOn

lemma zetaTimesSubOne_one : zetaTimesSubOne 1 = 1 := Function.update_self 1 1 _

lemma zetaTimesSubOne_ne_one {z : ℂ} (hz : z ≠ 1) :
    zetaTimesSubOne z = (z - 1) * riemannZeta z := Function.update_of_ne hz _ _

/-- Bound on `‖riemannZeta z‖` on the circle `‖z - 2‖ = 3/2`. -/
lemma exists_zeta_sphere_bound :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ), ‖riemannZeta z‖ ≤ C₀ := by
  have hcomp : IsCompact (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)) := isCompact_sphere _ _
  have hne : (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  have hcont : ContinuousOn (fun z => ‖riemannZeta z‖) (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)) := by
    refine ContinuousOn.norm fun z hz => ?_
    have hz1 : z ≠ 1 := by
      intro h
      rw [h, Metric.mem_sphere, dist_eq_norm] at hz
      norm_num at hz
    exact (differentiableAt_riemannZeta hz1).continuousAt.continuousWithinAt
  obtain ⟨z₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨max 1 ‖riemannZeta z₀‖, le_max_left _ _, fun z hz => (hmax hz).trans (le_max_right _ _)⟩

/-- Convolution of four multiplicative functions with prime values `1, x, y, x*y` in `{-1, 0, 1}` is nonnegative. -/
lemma conv4_prime_pow_nonneg (x y : ℝ) (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1)
    (k : ℕ) :
    0 ≤ ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
      ∑ c ∈ Finset.range (k + 1 - a - b), x ^ a * y ^ b * (x * y) ^ c := by
  -- Helper: convolution of 1 and (-1) at m is 1 if even, 0 if odd, always ≥ 0
  have h1m1 : ∀ m : ℕ, 0 ≤ ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have : ∑ j ∈ Finset.range (r + r + 1 + 1), (-1 : ℝ) ^ j = 0 := by
          clear ih
          induction r with
          | zero => simp [Finset.sum_range_succ]
          | succ r ih' =>
            rw [show (r + 1) + (r + 1) + 1 + 1 = (r + r + 1 + 1) + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ih']
            have h1 : (-1 : ℝ) ^ (r + r + 1 + 1) = 1 := by
              rw [show r + r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
            have h2 : (-1 : ℝ) ^ (r + r + 1 + 1 + 1) = -1 := by
              rw [pow_succ, h1]; norm_num
            linarith
        linarith
      · rw [Finset.sum_range_succ]
        have h1 : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
        linarith
  -- Helper: alternating triangular sum T(m) = ∑_{b=0}^m ∑_{c=0}^{m-b} (-1)^(b+c)
  have htri_val : ∀ m : ℕ,
      (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) =
        if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (∑ b ∈ Finset.range (m + 2), ∑ c ∈ Finset.range (m + 2 - b), (-1 : ℝ) ^ (b + c)) =
          (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) +
          ((m + 2 : ℕ) : ℝ) * (-1 : ℝ) ^ (m + 1) := by
        rw [Finset.sum_range_succ]
        have hlast : ∑ c ∈ Finset.range (m + 2 - (m + 1)), (-1 : ℝ) ^ ((m + 1) + c) = (-1 : ℝ) ^ (m + 1) := by
          rw [show m + 2 - (m + 1) = 1 by omega]; simp
        rw [hlast]
        have hinner : ∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 2 - b), (-1 : ℝ) ^ (b + c) =
            (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) +
            ∑ _b ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Finset.mem_range] at hb
          rw [show m + 2 - b = (m + 1 - b) + 1 by omega, Finset.sum_range_succ]
          congr 1; congr 1; omega
        rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      rw [hsplit, ih]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hev : Even (r + r) := ⟨r, rfl⟩
        have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
        rw [if_pos hev, if_neg hnev]
        have hp : (-1 : ℝ) ^ (r + r + 1) = -1 := by
          rw [pow_succ, show r + r = 2 * r by omega, pow_mul]; norm_num
        rw [hp, show (r + r) / 2 = r by omega, show (r + r + 1) / 2 = r by omega]
        push_cast; ring
      · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
        have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
        rw [if_neg hnev, if_pos hev]
        have hp : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
        rw [hp, show (2 * r + 1) / 2 = r by omega, show (2 * r + 1 + 1) / 2 = r + 1 by omega]
        push_cast; ring
  have hsum_tri_nn : ∀ n : ℕ,
      0 ≤ ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        ∑ c ∈ Finset.range (n + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
    intro n
    have hrew : (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        ∑ c ∈ Finset.range (n + 1 - a - b), (-1 : ℝ) ^ (b + c)) =
        ∑ m ∈ Finset.range (n + 1),
          (if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_range_reflect (fun m =>
        if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ)) (n + 1)]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      have hm : n + 1 - 1 - a = n - a := by omega
      rw [hm, ← htri_val (n - a)]
      have hlen : n - a + 1 = n + 1 - a := by omega
      rw [hlen]
    rw [hrew]
    have hval : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1),
        (if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ))) =
        if Even n then ((n / 2 + 1 : ℕ) : ℝ) else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have hev : Even (r + r) := ⟨r, rfl⟩
          have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
          simp only [hev, hnev, ↓reduceIte, show (r + r) / 2 = r by omega, show (r + r + 1) / 2 = r by omega]
          ring
        · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
          have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
          simp only [hev, hnev, ↓reduceIte]
          ring
    rw [hval n]
    split_ifs <;> positivity
  have hcube_tri : ∀ f : ℕ → ℕ → ℕ → ℝ,
      (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), f a b c) =
      ∑ p ∈ ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
        (fun p => p.1.1 + p.1.2 + p.2 ≤ k), f p.1.1 p.1.2 p.2 := by
    intro f
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [← Finset.sum_subset (show Finset.range (k + 1 - a) ⊆ Finset.range (k + 1) by
      intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_range] at hb
      rw [← Finset.sum_subset (show Finset.range (k + 1 - a - b) ⊆ Finset.range (k + 1) by
        intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.mem_range] at hc
        dsimp only; rw [if_pos (by omega)]
      · intro c hc hnc
        rw [Finset.mem_range] at hc hnc
        dsimp only; rw [if_neg (by omega)]
    · intro b hb hnb
      rw [Finset.mem_range] at hb hnb
      refine Finset.sum_eq_zero fun c _ => by dsimp only; rw [if_neg (by omega)]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · have hrew : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (0 : ℝ) ^ a * (-1 : ℝ) ^ b * (0 * -1 : ℝ) ^ c) =
        ∑ b ∈ Finset.range (k + 1), (-1 : ℝ) ^ b := by
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, one_mul, Nat.sub_zero, zero_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.sum_eq_single 0]
        · simp
        · intro c _ hc0; simp [zero_pow hc0]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at hb ⊢; omega
      · intro a _ ha0
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [zero_pow ha0]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))
    rw [hrew]; exact h1m1 k
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · -- (1, -1)
    convert hsum_tri_nn k using 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [one_pow, one_mul, one_mul, pow_add]
  · -- (-1, 0)
    have hrew : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (0 : ℝ) ^ b * (-1 * 0 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), (-1 : ℝ) ^ a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one, Nat.sub_zero, mul_zero]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro c _ hc0; simp [zero_pow hc0]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
      · intro b _ hb0
        refine Finset.sum_eq_zero fun c _ => by simp [zero_pow hb0]
      · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
    rw [hrew]; exact h1m1 k
  · -- (-1, 1): swap (a, b, c) -> (b, a, c) on the cube filter
    have hswap : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (1 : ℝ) ^ b * (-1 * 1 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
          ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
      rw [hcube_tri, hcube_tri]
      refine Finset.sum_bij (fun p _ => ((p.1.2, p.1.1), p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, c₂⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact ⟨((q.1.2, q.1.1), q.2), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
      · intro p _; simp [pow_add]
    rw [hswap]; exact hsum_tri_nn k
  · -- (-1, -1): rotate (a, b, c) -> (c, a, b) on the cube filter
    have hrot : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * (-1 * -1 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
          ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
      rw [hcube_tri, hcube_tri]
      refine Finset.sum_bij (fun p _ => ((p.2, p.1.1), p.1.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, c₂⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact ⟨((q.1.2, q.2), q.1.1), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
      · intro p _; simp [show (-1 : ℝ) * -1 = 1 by norm_num, pow_add]
    rw [hrot]; exact hsum_tri_nn k

private noncomputable def charToAF {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else χ n, by simp⟩

private lemma charToAF_isMultiplicative {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (charToAF χ).IsMultiplicative := by
  refine ⟨by simp [charToAF], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [charToAF]
  · by_cases hn : n = 0
    · subst hn; simp [charToAF]
    · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
      simp [charToAF, hm, hn, hmn, map_mul]

private lemma charToAF_LSeries_eq {N : ℕ} (χ : DirichletCharacter ℂ N) (z : ℂ) :
    LSeries (charToAF χ ·) z = LSeries (fun n : ℕ => χ n) z := by
  refine LSeries_congr ?_ z
  intro n hn
  simp [charToAF, hn]

private lemma charToAF_LSeriesSummable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (hz : 1 < z.re) : LSeriesSummable (charToAF χ ·) z := by
  refine (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · simp [charToAF, hn]

private noncomputable def estChi3 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    DirichletCharacter ℂ (q₁ * q₂) :=
  DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
  DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂

private noncomputable def estConv {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    ArithmeticFunction ℂ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
    charToAF χ₁ * charToAF χ₂ * charToAF (estChi3 χ₁ χ₂)

private lemma zetaAF_LSeriesSummable {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z := by
  refine (LSeriesSummable_one_iff.mpr hz).congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · simp [ArithmeticFunction.zeta_apply, hn, one_div]

private lemma zetaAF_LSeries_eq {z : ℂ} (hz : 1 < z.re) :
    LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z = riemannZeta z := by
  rw [← LSeries_one_eq_riemannZeta hz]
  refine LSeries_congr ?_ z
  intro n hn
  simp [ArithmeticFunction.zeta_apply, hn]

private lemma estChi3_prime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    {p : ℕ} (hp : p.Prime) :
    estChi3 χ₁ χ₂ p = χ₁ p * χ₂ p := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  dsimp only [estChi3]
  rw [MulChar.mul_apply]
  by_cases h1 : p ∣ q₁
  · have hc1 : χ₁ p = 0 := χ₁.map_nonunit (by
      rw [ZMod.isUnit_iff_coprime]
      intro hcop
      have := Nat.dvd_gcd (dvd_refl p) h1
      rw [hcop] at this
      exact hp.not_dvd_one this)
    have hc3 : DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ p = 0 :=
      (DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁).map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have := Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_left h1 q₂)
        rw [hcop] at this
        exact hp.not_dvd_one this)
    rw [hc1, hc3, zero_mul, zero_mul]
  · by_cases h2 : p ∣ q₂
    · have hc2 : χ₂ p = 0 := χ₂.map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have := Nat.dvd_gcd (dvd_refl p) h2
        rw [hcop] at this
        exact hp.not_dvd_one this)
      have hc3 : DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂ p = 0 :=
        (DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂).map_nonunit (by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have := Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_right h2 q₁)
          rw [hcop] at this
          exact hp.not_dvd_one this)
      rw [hc2, hc3, mul_zero, mul_zero]
    · have hcop : Nat.Coprime p (q₁ * q₂) :=
        (hp.coprime_iff_not_dvd.mpr h1).mul_right (hp.coprime_iff_not_dvd.mpr h2)
      have hu : IsUnit ((p : ℕ) : ZMod (q₁ * q₂)) := (ZMod.isUnit_iff_coprime p (q₁ * q₂)).mpr hcop
      have hpeq : ((p : ℕ) : ZMod (q₁ * q₂)) = (hu.unit : ZMod (q₁ * q₂)) := hu.unit_spec.symm
      rw [hpeq, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ q₂) hu.unit,
        DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left q₂ q₁) hu.unit,
        ← hpeq, ZMod.cast_natCast (dvd_mul_right q₁ q₂) p, ZMod.cast_natCast (dvd_mul_left q₂ q₁) p]

private lemma estConv_isMultiplicative {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    (estConv χ₁ χ₂).IsMultiplicative := by
  have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ)).IsMultiplicative := by
    refine ⟨by simp [ArithmeticFunction.zeta_apply], fun {m n} _ => ?_⟩
    by_cases hm : m = 0
    · subst hm; simp [ArithmeticFunction.zeta_apply]
    · by_cases hn : n = 0
      · subst hn; simp [ArithmeticFunction.zeta_apply]
      · simp [ArithmeticFunction.zeta_apply, hm, hn]
  exact ((hz.mul (charToAF_isMultiplicative χ₁)).mul
    (charToAF_isMultiplicative χ₂)).mul (charToAF_isMultiplicative (estChi3 χ₁ χ₂))

private lemma estConv_prime_pow_nonneg {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hχ₁₂ : χ₁ ^ 2 = 1) (hχ₂₂ : χ₂ ^ 2 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ estConv χ₁ χ₂ (p ^ k) := by
  let χ₃ := estChi3 χ₁ χ₂
  have h1 : ∀ (f g : ArithmeticFunction ℂ) (m : ℕ),
      (f * g) (p ^ m) = ∑ i ∈ Finset.range (m + 1), f (p ^ i) * g (p ^ (m - i)) := by
    intro f g m
    rw [ArithmeticFunction.mul_apply]
    symm
    refine Finset.sum_bij (fun i _ => (p ^ i, p ^ (m - i))) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨by rw [← pow_add, show i + (m - i) = m by omega], pow_ne_zero m hp.ne_zero⟩
    · intro i₁ _ i₂ _ heq
      have hfst : p ^ i₁ = p ^ i₂ := congrArg Prod.fst heq
      exact Nat.pow_right_injective hp.two_le hfst
    · intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨i, him, hx1⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hx.1.symm⟩
      have hx2 : x.2 = p ^ (m - i) := by
        apply mul_left_cancel₀ (pow_ne_zero i hp.ne_zero)
        rw [← hx1, hx.1, hx1, ← pow_add, show i + (m - i) = m by omega]
      exact ⟨i, Finset.mem_range.mpr (by omega), Prod.ext hx1.symm hx2.symm⟩
    · intro _ _; rfl
  have hval : ∀ {N : ℕ} (χ : DirichletCharacter ℂ N) (m : ℕ),
      charToAF χ (p ^ m) = (χ p) ^ m := fun {N} χ m => by
    simp [charToAF, hp.ne_zero, map_pow]
  have hstep1 : ∀ m : ℕ, ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ m) =
      ∑ i ∈ Finset.range (m + 1), (χ₁ p) ^ i := fun m => by
    rw [h1]
    have hrev : ∑ i ∈ Finset.range (m + 1), (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p ^ i) *
        charToAF χ₁ (p ^ (m - i)) = ∑ i ∈ Finset.range (m + 1), (χ₁ p) ^ (m - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hval]; simp [ArithmeticFunction.zeta_apply, hp.ne_zero]
    rw [hrev]; exact Finset.sum_range_reflect (fun i => (χ₁ p) ^ i) (m + 1)
  have hstep2 : ∀ m : ℕ, (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
      charToAF χ₂) (p ^ m) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j := fun m => by
    rw [h1]
    have hrev : ∑ j ∈ Finset.range (m + 1),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ j) *
          charToAF χ₂ (p ^ (m - j)) =
        ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - j + 1), (χ₁ p) ^ i * (χ₂ p) ^ j := by
      have hr := Finset.sum_range_reflect (fun j =>
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - j)) *
          charToAF χ₂ (p ^ j)) (m + 1)
      calc ∑ j ∈ Finset.range (m + 1),
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ j) *
              charToAF χ₂ (p ^ (m - j))
          = ∑ j ∈ Finset.range (m + 1),
              ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - (m + 1 - 1 - j))) *
                charToAF χ₂ (p ^ (m + 1 - 1 - j)) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_range] at hj
              rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
        _ = ∑ j ∈ Finset.range (m + 1),
              ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - j)) *
                charToAF χ₂ (p ^ j) := hr
        _ = ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - j + 1), (χ₁ p) ^ i * (χ₂ p) ^ j :=
              Finset.sum_congr rfl fun j _ => by rw [hstep1, hval, Finset.sum_mul]
    rw [hrev, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ heq; rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; obtain ⟨rfl, rfl⟩ := heq; rfl
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
    · intro _ _; rfl
  have hconv_val : estConv χ₁ χ₂ (p ^ k) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
        ∑ l ∈ Finset.range (k + 1 - i - j), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
    dsimp only [estConv]; rw [h1]
    have h3 : ∑ l ∈ Finset.range (k + 1),
        (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
          charToAF χ₂) (p ^ l) * charToAF χ₃ (p ^ (k - l)) =
        ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
          ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
      have hr := Finset.sum_range_reflect (fun l =>
        (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
          charToAF χ₂) (p ^ (k - l)) * charToAF χ₃ (p ^ l)) (k + 1)
      calc ∑ l ∈ Finset.range (k + 1),
            (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
              charToAF χ₂) (p ^ l) * charToAF χ₃ (p ^ (k - l))
          = ∑ l ∈ Finset.range (k + 1),
              (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
                charToAF χ₂) (p ^ (k - (k + 1 - 1 - l))) * charToAF χ₃ (p ^ (k + 1 - 1 - l)) := by
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [Finset.mem_range] at hl
              rw [show k + 1 - 1 - l = k - l by omega, show k - (k - l) = l by omega]
        _ = ∑ l ∈ Finset.range (k + 1),
              (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
                charToAF χ₂) (p ^ (k - l)) * charToAF χ₃ (p ^ l) := hr
        _ = ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
              ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l :=
              Finset.sum_congr rfl fun l _ => by
                rw [hstep2, hval, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    rw [h3]
    have hcube : ∀ f : ℕ → ℕ → ℕ → ℂ,
        (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1 - x),
          ∑ z ∈ Finset.range (k + 1 - x - y), f x y z) =
        ∑ q ∈ ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
          (fun q => q.1.1 + q.1.2 + q.2 ≤ k), f q.1.1 q.1.2 q.2 := by
      intro f
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      rw [← Finset.sum_subset (show Finset.range (k + 1 - x) ⊆ Finset.range (k + 1) by
        intro y hy; rw [Finset.mem_range] at hy ⊢; omega)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mem_range] at hy
        rw [← Finset.sum_subset (show Finset.range (k + 1 - x - y) ⊆ Finset.range (k + 1) by
          intro z hz; rw [Finset.mem_range] at hz ⊢; omega)]
        · refine Finset.sum_congr rfl fun z hz => by rw [Finset.mem_range] at hz; dsimp only; rw [if_pos (by omega)]
        · intro z hz hnz; rw [Finset.mem_range] at hz hnz; dsimp only; rw [if_neg (by omega)]
      · intro y hy hny; rw [Finset.mem_range] at hy hny
        exact Finset.sum_eq_zero fun z _ => by dsimp only; rw [if_neg (by omega)]
    have hlhs_eq : (∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
        ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l) =
        ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1 - l),
          ∑ j ∈ Finset.range (k + 1 - l - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [show k - l + 1 = k + 1 - l by omega]
    rw [hlhs_eq, hcube, hcube]
    refine Finset.sum_bij (fun q _ => ((q.1.2, q.2), q.1.1)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ heq; rcases q₁ with ⟨⟨l₁, i₁⟩, j₁⟩; rcases q₂ with ⟨⟨l₂, i₂⟩, j₂⟩
      simp only [Prod.mk.injEq] at heq; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      exact ⟨((q.2, q.1.1), q.1.2), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
    · intro _ _; rfl
  rw [hconv_val, estChi3_prime χ₁ χ₂ hp]
  obtain ⟨hi1, hr1⟩ := real_char_im_eq_zero hχ₁₂ p
  obtain ⟨hi2, hr2⟩ := real_char_im_eq_zero hχ₂₂ p
  have hc1 : χ₁ p = ((χ₁ p).re : ℂ) := Complex.ext rfl (by simpa using hi1)
  have hc2 : χ₂ p = ((χ₂ p).re : ℂ) := Complex.ext rfl (by simpa using hi2)
  rw [hc1, hc2]
  have hcast : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
      ∑ l ∈ Finset.range (k + 1 - i - j),
        (((χ₁ p).re : ℂ) ^ i * ((χ₂ p).re : ℂ) ^ j * (((χ₁ p).re : ℂ) * ((χ₂ p).re : ℂ)) ^ l)) =
      (((∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
        ∑ l ∈ Finset.range (k + 1 - i - j),
          ((χ₁ p).re) ^ i * ((χ₂ p).re) ^ j * (((χ₁ p).re) * ((χ₂ p).re)) ^ l : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.zero_le_real]
  exact conv4_prime_pow_nonneg _ _ hr1 hr2 k

/-- Helper 1 for Estermann: the 4-fold Dirichlet convolution `a = ζ * χ₁ * χ₂ * χ₃` is nonnegative,
has `a 1 = 1`, `LSeries a z = ζ(z) L₁(z) L₂(z) L₃(z)` for `Re z > 1`, and abscissa `≤ 1`. -/
private lemma estermann_conv_props {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hχ₁₂ : χ₁ ^ 2 = 1) (hχ₂₂ : χ₂ ^ 2 = 1) :
    estConv χ₁ χ₂ 1 = 1 ∧ (∀ n : ℕ, 0 ≤ estConv χ₁ χ₂ n) ∧
      (∀ z : ℂ, 1 < z.re →
        LSeries (estConv χ₁ χ₂ ·) z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
          DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction (estChi3 χ₁ χ₂) z) ∧
      LSeries.abscissaOfAbsConv (estConv χ₁ χ₂ ·) ≤ 1 := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let χ₃ := estChi3 χ₁ χ₂
  let a := estConv χ₁ χ₂
  have ha_mult : a.IsMultiplicative := estConv_isMultiplicative χ₁ χ₂
  have ha1 : a 1 = 1 := ha_mult.1
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [a]
    · rw [ha_mult.multiplicative_factorization a hn0]
      exact Finset.prod_nonneg fun p hp =>
        estConv_prime_pow_nonneg χ₁ χ₂ hχ₁₂ hχ₂₂
          (Nat.prime_of_mem_primeFactors (by simpa using hp)) (n.factorization p)
  have hLa_eq : ∀ z : ℂ, 1 < z.re →
      LSeries (a ·) z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z := by
    intro z hz
    have hsζ := zetaAF_LSeriesSummable hz
    have hs1 := charToAF_LSeriesSummable χ₁ hz
    have hs2 := charToAF_LSeriesSummable χ₂ hz
    have hs3 := charToAF_LSeriesSummable χ₃ hz
    have hmul1 := ArithmeticFunction.LSeriesSummable_mul hsζ hs1
    have hmul2 := ArithmeticFunction.LSeriesSummable_mul hmul1 hs2
    have h1 : LSeries (a ·) z =
        LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z *
        LSeries (fun n => charToAF χ₁ n) z *
        LSeries (fun n => charToAF χ₂ n) z *
        LSeries (fun n => charToAF χ₃ n) z := by
      dsimp only [a, estConv]
      rw [ArithmeticFunction.LSeries_mul' hmul2 hs3, ArithmeticFunction.LSeries_mul' hmul1 hs2,
        ArithmeticFunction.LSeries_mul' hsζ hs1]
    rw [h1, zetaAF_LSeries_eq hz, charToAF_LSeries_eq, charToAF_LSeries_eq, charToAF_LSeries_eq,
      DirichletCharacter.LFunction_eq_LSeries χ₁ hz, DirichletCharacter.LFunction_eq_LSeries χ₂ hz,
      DirichletCharacter.LFunction_eq_LSeries χ₃ hz]
  have habs_le : LSeries.abscissaOfAbsConv (a ·) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    have hz : 1 < (x : ℂ).re := by simpa using hx
    exact ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable hz) (charToAF_LSeriesSummable χ₁ hz))
        (charToAF_LSeriesSummable χ₂ hz))
      (charToAF_LSeriesSummable χ₃ hz)
  exact ⟨ha1, ha_nonneg, hLa_eq, habs_le⟩

set_option maxHeartbeats 600000 in
/-- Core Estermann inequality for two real characters `χ₁` (mod `q₁`), `χ₂` (mod `q₂`) whose product `χ₃` (mod `q₁*q₂`) is nontrivial. -/
theorem estermann_ineq :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
        (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
        (_hχ₁ : χ₁ ≠ 1) (_hχ₂ : χ₂ ≠ 1) (_hχ₁₂ : χ₁ ^ 2 = 1) (_hχ₂₂ : χ₂ ^ 2 = 1),
        letI : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
        let χ₃ : DirichletCharacter ℂ (q₁ * q₂) :=
          DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
        χ₃ ≠ 1 →
        ∀ β : ℝ, (7 / 8 : ℝ) ≤ β → β < 1 →
          let lam : ℝ := (DirichletCharacter.LFunction χ₁ 1 *
            DirichletCharacter.LFunction χ₂ 1 * DirichletCharacter.LFunction χ₃ 1).re
          let Fβ : ℝ := (riemannZeta (β : ℂ) * DirichletCharacter.LFunction χ₁ (β : ℂ) *
            DirichletCharacter.LFunction χ₂ (β : ℂ) * DirichletCharacter.LFunction χ₃ (β : ℂ)).re
          ∀ M : ℕ, 1 ≤ M →
            1 - lam * ((2 - β) ^ M) / (1 - β) -
              4 * C₁ * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) ≤ Fβ := by
  obtain ⟨C₀, hC₀ge, hC₀⟩ := exists_zeta_sphere_bound
  refine ⟨1331 * C₀ + 54, by linarith, ?_⟩
  intro q₁ q₂ _ _ χ₁ χ₂ hχ₁ hχ₂ hχ₁₂ hχ₂₂ χ₃ hχ₃ β hβl hβu lam Fβ M hM1
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have hχ₃₂ : χ₃ ^ 2 = 1 := by
    dsimp only [χ₃]
    rw [mul_pow, ← map_pow, ← map_pow, hχ₁₂, hχ₂₂, map_one, map_one, one_mul]
  let a : ArithmeticFunction ℂ := estConv χ₁ χ₂
  obtain ⟨ha1, ha_nonneg, hLa_eq, habs_le⟩ := estermann_conv_props χ₁ χ₂ hχ₁₂ hχ₂₂
  -- Entire function H(z) = zetaTimesSubOne z * L₁ z * L₂ z * L₃ z, and G = dslope H 1
  let H : ℂ → ℂ := fun z => zetaTimesSubOne z * DirichletCharacter.LFunction χ₁ z *
    DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z
  have hHdiff : Differentiable ℂ H :=
    ((differentiable_zetaTimesSubOne.mul (DirichletCharacter.differentiable_LFunction hχ₁)).mul
      (DirichletCharacter.differentiable_LFunction hχ₂)).mul
      (DirichletCharacter.differentiable_LFunction hχ₃)
  let lamC : ℂ := DirichletCharacter.LFunction χ₁ 1 *
    DirichletCharacter.LFunction χ₂ 1 * DirichletCharacter.LFunction χ₃ 1
  have hH1 : H 1 = lamC := by simp [H, lamC, zetaTimesSubOne_one]
  let G : ℂ → ℂ := dslope H 1
  have hGdiff : Differentiable ℂ G := by
    have hOn := (Complex.differentiableOn_dslope (c := (1 : ℂ)) (s := Set.univ) Filter.univ_mem).mpr
      hHdiff.differentiableOn
    exact differentiableOn_univ.mp hOn
  have hG_ne : ∀ z : ℂ, z ≠ 1 →
      G z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z - lamC / (z - 1) := by
    intro z hz
    dsimp only [G]
    rw [dslope_of_ne _ hz, slope_def_field, hH1]
    dsimp only [H]
    rw [zetaTimesSubOne_ne_one hz]
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp
  -- lamC is real
  have hlam_im : lamC.im = 0 := by
    have h1 := LFunction_im_eq_zero_of_real hχ₁ hχ₁₂ one_pos
    have h2 := LFunction_im_eq_zero_of_real hχ₂ hχ₂₂ one_pos
    have h3 := LFunction_im_eq_zero_of_real hχ₃ hχ₃₂ one_pos
    simp only [lamC, ofReal_one] at h1 h2 h3 ⊢
    simp [Complex.mul_im, h1, h2, h3]
  have hlam_eq : lamC = (lam : ℂ) := Complex.ext rfl (by simpa using hlam_im)
  -- Sphere bound on G on |z - 2| = 3/2
  have hG_sphere : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ),
      ‖G z‖ ≤ (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) := by
    intro z hz
    have hdist : ‖z - 2‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzre : (1 / 2 : ℝ) ≤ z.re := by
      have : |z.re - 2| ≤ 3 / 2 := by
        have := Complex.abs_re_le_norm (z - 2)
        simpa [hdist] using this
      linarith [(abs_le.mp this).1]
    have hznorm : ‖z‖ ≤ 7 / 2 := by
      calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
        _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = 3 / 2 + 2 := by rw [hdist]; norm_num
        _ = 7 / 2 := by norm_num
    have hz1norm : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have htri : ‖z - 2‖ ≤ ‖z - 1‖ + ‖(-1 : ℂ)‖ := by
        have : z - 2 = (z - 1) + (-1) := by ring
        rw [this]; exact norm_add_le _ _
      rw [hdist, norm_neg, norm_one] at htri
      linarith
    have hz1 : z ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hz1norm; linarith
    rw [hG_ne z hz1]
    have hbζ : ‖riemannZeta z‖ ≤ C₀ := hC₀ z hz
    have hb1 : ‖DirichletCharacter.LFunction χ₁ z‖ ≤ 11 * (q₁ : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₁ hχ₁ hzre).trans (by nlinarith [show (0 : ℝ) ≤ q₁ by positivity])
    have hb2 : ‖DirichletCharacter.LFunction χ₂ z‖ ≤ 11 * (q₂ : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₂ hχ₂ hzre).trans (by nlinarith [show (0 : ℝ) ≤ q₂ by positivity])
    have hb3 : ‖DirichletCharacter.LFunction χ₃ z‖ ≤ 11 * ((q₁ * q₂ : ℕ) : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₃ hχ₃ hzre).trans (by nlinarith [show (0 : ℝ) ≤ (q₁ * q₂ : ℕ) by positivity])
    have hbl1 : ‖DirichletCharacter.LFunction χ₁ 1‖ ≤ 3 * (q₁ : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₁ hχ₁ (s := 1) (by norm_num)
    have hbl2 : ‖DirichletCharacter.LFunction χ₂ 1‖ ≤ 3 * (q₂ : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₂ hχ₂ (s := 1) (by norm_num)
    have hbl3 : ‖DirichletCharacter.LFunction χ₃ 1‖ ≤ 3 * ((q₁ * q₂ : ℕ) : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₃ hχ₃ (s := 1) (by norm_num)
    have hF : ‖riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z‖ ≤
        1331 * C₀ * ((q₁ * q₂ : ℝ) ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul]
      push_cast at hb3
      have h12 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ ≤ C₀ * (11 * q₁) :=
        mul_le_mul hbζ hb1 (norm_nonneg _) (by positivity)
      have h123 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ ≤ C₀ * (11 * q₁) * (11 * q₂) :=
        mul_le_mul h12 hb2 (norm_nonneg _) (by positivity)
      have h1234 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ * ‖DirichletCharacter.LFunction χ₃ z‖ ≤
          C₀ * (11 * q₁) * (11 * q₂) * (11 * (q₁ * q₂)) :=
        mul_le_mul h123 hb3 (norm_nonneg _) (by positivity)
      linarith
    have hL : ‖lamC / (z - 1)‖ ≤ 54 * ((q₁ * q₂ : ℝ) ^ 2) := by
      rw [norm_div]
      have hlam_b : ‖lamC‖ ≤ 27 * ((q₁ * q₂ : ℝ) ^ 2) := by
        dsimp only [lamC]; rw [norm_mul, norm_mul]; push_cast at hbl3
        have h12 := mul_le_mul hbl1 hbl2 (norm_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hbl3 (norm_nonneg _) (by positivity)
        linarith
      calc ‖lamC‖ / ‖z - 1‖ ≤ (27 * ((q₁ * q₂ : ℝ) ^ 2)) / (1 / 2) :=
            div_le_div₀ (by positivity) hlam_b (by norm_num) hz1norm
        _ = 54 * ((q₁ * q₂ : ℝ) ^ 2) := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  -- Taylor series of G centered at 2 evaluated at β
  have hTaylor := Complex.hasSum_taylorSeries_of_entire hGdiff 2 (β : ℂ)
  -- Identify iteratedDeriv m G 2 using equality on {z | 1 < z.re}
  have hEqGt1 : Set.EqOn G (fun z => LSeries (a ·) z - lamC * (z - 1)⁻¹) {z : ℂ | 1 < z.re} := by
    intro z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    rw [hG_ne z hz1]
    exact congrArg (· - lamC * (z - 1)⁻¹) (hLa_eq z hz).symm |>.trans (by ring) |> fun h => by
      rw [div_eq_mul_inv]; exact h
  have hOpenGt1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2mem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
  have hinv_deriv : ∀ m : ℕ, iteratedDeriv m (fun z : ℂ => lamC * (z - 1)⁻¹) (2 : ℂ) =
      lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ)) := by
    have hgen : ∀ m : ℕ, ∀ z : ℂ, z ≠ 1 →
        iteratedDeriv m (fun w : ℂ => lamC * (w - 1)⁻¹) z =
          lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (z - 1) ^ (-(m + 1 : ℤ))) := by
      intro m
      induction m with
      | zero => intro z _; simp
      | succ m ih =>
        intro z hz
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv m (fun w : ℂ => lamC * (w - 1)⁻¹) =ᶠ[𝓝 z]
            fun w => lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (w - 1) ^ (-(m + 1 : ℤ))) := by
          filter_upwards [isOpen_ne.mem_nhds hz] with w hw
          exact ih w hw
        rw [hev.deriv_eq]
        have hd : HasDerivAt (fun w : ℂ => lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (w - 1) ^ (-(m + 1 : ℤ))))
            (lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (((-(m + 1 : ℤ) : ℤ) : ℂ) * (z - 1) ^ (-(m + 1 : ℤ) - 1)))) z := by
          refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
          have hsub : HasDerivAt (fun w : ℂ => w - 1) 1 z :=
            (hasDerivAt_id z).sub_const 1
          have hzpow := hasDerivAt_zpow (-(m + 1 : ℤ)) (z - 1) (Or.inl (sub_ne_zero.mpr hz))
          have hcomp := hzpow.comp z hsub
          simpa only [Function.comp_def, mul_one] using hcomp
        rw [hd.deriv]
        have hexp : (-(m + 1 : ℤ) - 1 : ℤ) = -((m + 1 : ℕ) + 1 : ℤ) := by omega
        rw [hexp, Nat.factorial_succ]
        push_cast
        ring
    intro m
    have h := hgen m 2 (by norm_num)
    rw [show (2 : ℂ) - 1 = 1 by norm_num, one_zpow, mul_one] at h
    exact h
  have hderivG : ∀ m : ℕ,
      iteratedDeriv m G 2 =
        iteratedDeriv m (LSeries (a ·)) 2 - lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ)) := by
    intro m
    rw [hEqGt1.iteratedDeriv_of_isOpen hOpenGt1 m h2mem]
    have hAn1 : AnalyticAt ℂ (LSeries (a ·)) 2 := by
      have hdiff : DifferentiableOn ℂ (LSeries (a ·)) {z : ℂ | 1 < z.re} := by
        have hEqRhs : Set.EqOn (LSeries (a ·))
            (fun z => riemannZeta z * DirichletCharacter.LFunction χ₁ z *
              DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z)
            {z : ℂ | 1 < z.re} := fun z hz => hLa_eq z hz
        refine DifferentiableOn.congr ?_ hEqRhs
        intro z hz
        have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
        exact ((((differentiableAt_riemannZeta hz1).mul
          (DirichletCharacter.differentiable_LFunction hχ₁ z)).mul
          (DirichletCharacter.differentiable_LFunction hχ₂ z)).mul
          (DirichletCharacter.differentiable_LFunction hχ₃ z)).differentiableWithinAt
      exact hdiff.analyticAt (hOpenGt1.mem_nhds h2mem)
    have hinvAn : AnalyticAt ℂ (fun z : ℂ => (z - 1)⁻¹) 2 :=
      (analyticAt_id.sub analyticAt_const).inv (by norm_num)
    have hAn2 : AnalyticAt ℂ (fun z : ℂ => lamC * (z - 1)⁻¹) 2 :=
      analyticAt_const.mul hinvAn
    change iteratedDeriv m ((LSeries (a ·)) - (fun z => lamC * (z - 1)⁻¹)) 2 = _
    rw [iteratedDeriv_sub (hAn1.contDiffAt.of_le le_top) (hAn2.contDiffAt.of_le le_top),
      hinv_deriv m]
  -- Each term in the Taylor series at β:
  let c : ℕ → ℂ := fun m => (m.factorial : ℂ)⁻¹ * ((β : ℂ) - 2) ^ m * iteratedDeriv m G 2
  have hTaylor' : HasSum c (G (β : ℂ)) :=
    hTaylor.congr_fun fun m => by simp [c, smul_eq_mul, mul_assoc]
  -- Split Taylor series at M: G β = (∑_{m < M} c m) + (∑'_{m} c (m + M))
  have hsplit : G (β : ℂ) = (∑ m ∈ Finset.range M, c m) + ∑' m : ℕ, c (m + M) :=
    hTaylor'.tsum_eq.symm.trans (hTaylor'.summable.sum_add_tsum_nat_add M).symm
  -- Real part of head sum:
  have hhead_re : ∀ m : ℕ, (c m).re =
      (((m.factorial : ℝ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re) - lam) *
        (2 - β) ^ m := by
    intro m
    dsimp only [c]
    rw [hderivG m]
    have hneg : ((β : ℂ) - 2) ^ m = (-1 : ℂ) ^ m * ((2 - β : ℝ) : ℂ) ^ m := by
      rw [← mul_pow]; congr 1; push_cast; ring
    have hfact_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrew : (m.factorial : ℂ)⁻¹ * ((β : ℂ) - 2) ^ m *
        (iteratedDeriv m (LSeries (a ·)) 2 - lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ))) =
        ((m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2) - lamC) *
          ((2 - β : ℝ) : ℂ) ^ m := by
      rw [hneg]
      have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
      field_simp
      linear_combination -lamC * (m.factorial : ℂ) * ((2 - β : ℝ) : ℂ) ^ m * hsq
    rw [hrew, ← ofReal_pow, mul_re, ofReal_im, mul_zero, sub_zero, sub_re, ← ofReal_natCast,
      ← ofReal_inv, mul_re, ofReal_im, zero_mul, sub_zero, hlam_eq, ofReal_re, ofReal_re, ofReal_re]
  have hb_nonneg : ∀ m : ℕ, 0 ≤ ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re := by
    intro m
    have hlt2 : (1 : EReal) < ((2 : ℝ) : EReal) := by
      change ((1 : ℝ) : EReal) < ((2 : ℝ) : EReal)
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    have h := LSeries.iteratedDeriv_alternating ha_nonneg (x := (2 : ℝ))
      (lt_of_le_of_lt habs_le hlt2) m
    have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [h2c] at h
    exact (Complex.le_def.mp h).1
  have hb0_ge_one : 1 ≤ (LSeries (a ·) 2).re := by
    have hsum : Summable (LSeries.term (a ·) 2) := by
      have hz2 : 1 < (2 : ℂ).re := by norm_num
      exact ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul
          (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable hz2) (charToAF_LSeriesSummable χ₁ hz2))
          (charToAF_LSeriesSummable χ₂ hz2))
        (charToAF_LSeriesSummable χ₃ hz2)
    have hsum_re : Summable (fun n : ℕ => (LSeries.term (a ·) 2 n).re) :=
      Complex.reCLM.summable hsum
    rw [LSeries, Complex.re_tsum hsum]
    have h1 : (LSeries.term (a ·) 2 1).re = 1 := by
      rw [LSeries.term_of_ne_zero one_ne_zero, ha1]; simp
    have hnn : ∀ n : ℕ, 0 ≤ (LSeries.term (a ·) 2 n).re := fun n =>
      (Complex.le_def.mp (LSeries.term_nonneg (ha_nonneg n) 2)).1
    have := hsum_re.le_tsum 1 (fun n _ => hnn n)
    linarith
  have hhead_ge : 1 - lam * ((2 - β) ^ M - 1) / (1 - β) ≤ (∑ m ∈ Finset.range M, c m).re := by
    rw [Complex.re_sum]
    simp_rw [hhead_re]
    -- Split sum of (b_m - lam) * (2 - β)^m
    have hsplit_sum : ∑ m ∈ Finset.range M,
        ((m.factorial : ℝ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re - lam) *
          (2 - β) ^ m =
        (∑ m ∈ Finset.range M, (m.factorial : ℝ)⁻¹ *
          ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re * (2 - β) ^ m) -
        lam * (∑ m ∈ Finset.range M, (2 - β) ^ m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit_sum]
    have hgeom : ∑ m ∈ Finset.range M, (2 - β) ^ m = ((2 - β) ^ M - 1) / (1 - β) := by
      have hne : (2 - β : ℝ) ≠ 1 := by linarith
      rw [geom_sum_eq hne]
      congr 1; ring
    rw [hgeom]
    have hfirst_ge : (if M = 0 then 0 else 1) ≤ ∑ m ∈ Finset.range M, (m.factorial : ℝ)⁻¹ *
        ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re * (2 - β) ^ m := by
      cases M with
      | zero => simp
      | succ M =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [Finset.sum_range_succ']
        have hrest : 0 ≤ ∑ k ∈ Finset.range M, ((k + 1).factorial : ℝ)⁻¹ *
            ((-1 : ℂ) ^ (k + 1) * iteratedDeriv (k + 1) (LSeries (a ·)) 2).re * (2 - β) ^ (k + 1) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity) (hb_nonneg _))
            (pow_nonneg (by linarith) _)
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, mul_one,
          iteratedDeriv_zero]
        linarith
    cases M with
    | zero => omega
    | succ M =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hfirst_ge
      rw [← mul_div_assoc]; linarith
  -- Tail bound using Cauchy estimate on sphere 2 (3/2)
  have htail_le : ‖∑' m : ℕ, c (m + M)‖ ≤ 4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) := by
    have hcoeff : ∀ m : ℕ, ‖c m‖ ≤ (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
      intro m
      dsimp only [c]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
        (by norm_num : (0 : ℝ) < 3 / 2) hGdiff.diffContOnCl hG_sphere
      have hβ2 : ‖(β : ℂ) - 2‖ ≤ 9 / 8 := by
        rw [show (β : ℂ) - 2 = ((β - 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      calc (m.factorial : ℝ)⁻¹ * ‖(β : ℂ) - 2‖ ^ m * ‖iteratedDeriv m G 2‖
          ≤ (m.factorial : ℝ)⁻¹ * (9 / 8 : ℝ) ^ m *
            ((m.factorial : ℝ) * ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) / (3 / 2 : ℝ) ^ m) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hβ2 m) (by positivity))
                hcauchy (norm_nonneg _) (by positivity)
        _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
              have hdiv : (9 / 8 : ℝ) ^ m / (3 / 2 : ℝ) ^ m = (3 / 4 : ℝ) ^ m := by
                rw [← div_pow]; norm_num
              have hne : (m.factorial : ℝ) ≠ 0 := hfac_pos.ne'
              calc (m.factorial : ℝ)⁻¹ * (9 / 8 : ℝ) ^ m *
                    ((m.factorial : ℝ) * ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) / (3 / 2 : ℝ) ^ m)
                  = ((m.factorial : ℝ)⁻¹ * (m.factorial : ℝ)) *
                    ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) *
                    ((9 / 8 : ℝ) ^ m / (3 / 2 : ℝ) ^ m) := by ring
                _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
                    rw [inv_mul_cancel₀ hne, one_mul, hdiv]
    have hshift : Summable (fun m : ℕ => c (m + M)) := (summable_nat_add_iff M).mpr hTaylor'.summable
    have hgeom_sum : Summable (fun m : ℕ => (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ (m + M))) := by
      have h1 : Summable (fun m : ℕ => (3 / 4 : ℝ) ^ m) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 := (summable_nat_add_iff M).mpr h1
      exact h2.mul_left _
    calc ‖∑' m : ℕ, c (m + M)‖
        ≤ ∑' m : ℕ, ‖c (m + M)‖ := norm_tsum_le_tsum_norm hshift.norm
      _ ≤ ∑' m : ℕ, (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ (m + M)) :=
          hshift.norm.tsum_le_tsum (fun m => hcoeff (m + M)) hgeom_sum
      _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M * ∑' m : ℕ, (3 / 4 : ℝ) ^ m) := by
          simp_rw [pow_add, mul_comm ((3 / 4 : ℝ) ^ _ : ℝ) ((3 / 4 : ℝ) ^ M), ← mul_assoc, tsum_mul_left]
      _ = 4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  -- Combine head and tail with G β = Fβ - lam / (β - 1) = Fβ + lam / (1 - β)
  have hGβ_re : (G (β : ℂ)).re = Fβ + lam / (1 - β) := by
    have hβne : (β : ℂ) ≠ 1 := by exact_mod_cast hβu.ne
    rw [hG_ne (β : ℂ) hβne, sub_re, hlam_eq]
    have hdiv : ((lam : ℂ) / ((β : ℂ) - 1)).re = -(lam / (1 - β)) := by
      rw [show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_div, ofReal_re]
      have : β - 1 = -(1 - β) := by ring
      rw [this, div_neg]
    dsimp only [Fβ]; linarith
  have hre_split : (G (β : ℂ)).re = (∑ m ∈ Finset.range M, c m).re + (∑' m : ℕ, c (m + M)).re := by
    rw [hsplit, add_re]
  have htail_re : -(4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M)) ≤
      (∑' m : ℕ, c (m + M)).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_le)).1
    linarith
  have hcancel : lam * ((2 - β) ^ M - 1) / (1 - β) + lam / (1 - β) = lam * (2 - β) ^ M / (1 - β) := by
    have h1β : (1 - β : ℝ) ≠ 0 := by linarith
    field_simp; ring
  linarith

/-!
### Part 3: Jacobi Dirichlet Characters, Siegel's Theorem, and Dirichlet Hyperbola Limit
-/

/-- Existence of a quadratic nonresidue modulo an odd prime `p`. -/
lemma exists_legendreSym_eq_neg_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ r : ℕ, legendreSym p (r : ℤ) = -1 ∧ Nat.Coprime r p := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hu0 : u ≠ 0 := by
    intro h; subst h; exact hu ⟨0, by simp⟩
  have hleg : legendreSym p (u.val : ℤ) = -1 := by
    have h1 : (legendreSym p (u.val : ℤ)) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa [ZMod.natCast_zmod_val] using hu
    exact h1
  have hcop : Nat.Coprime u.val p := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hu0
  exact ⟨u.val, hleg, hcop⟩

/-- The quadratic Dirichlet character `n ↦ (n | d)` modulo any odd `d ≥ 3`. -/
def jacobiChar (d : ℕ) (hd : 1 < d) : DirichletCharacter ℂ d where
  toFun x := (jacobiSym (x.val : ℤ) d : ℂ)
  map_one' := by
    have : Fact (1 < d) := ⟨hd⟩
    simp [ZMod.val_one, jacobiSym.one_left]
  map_mul' x y := by
    have : NeZero d := ⟨by omega⟩
    have hmod : (((x * y).val : ℤ)) % (d : ℤ) = ((x.val : ℤ) * (y.val : ℤ)) % (d : ℤ) := by
      rw [ZMod.val_mul]
      push_cast
      rw [Int.emod_emod]
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
    push_cast; rfl
  map_nonunit' x hx := by
    have : NeZero d := ⟨by omega⟩
    have hnc : Nat.gcd x.val d ≠ 1 := by
      intro h; exact hx ((ZMod.isUnit_iff_coprime x.val d).mpr h |> fun h' => by simpa [ZMod.natCast_zmod_val] using h')
    have hgcd : ((x.val : ℤ)).gcd d ≠ 1 := by
      rwa [Int.gcd_natCast_natCast]
    have h0 : jacobiSym (x.val : ℤ) d = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr hgcd
    rw [h0, Int.cast_zero]

lemma jacobiChar_apply_nat (d : ℕ) (hd : 1 < d) (n : ℕ) :
    jacobiChar d hd (n : ZMod d) = (jacobiSym (n : ℤ) d : ℂ) := by
  have : NeZero d := ⟨by omega⟩
  change (jacobiSym ((n : ZMod d).val : ℤ) d : ℂ) = _
  have hmod : ((n % d : ℕ) : ℤ) = (n : ℤ) % (d : ℤ) := by omega
  rw [ZMod.val_natCast, hmod, ← jacobiSym.mod_left]

lemma jacobiChar_sq_eq_one (d : ℕ) (hd : 1 < d) : jacobiChar d hd ^ 2 = 1 := by
  have : NeZero d := ⟨by omega⟩
  ext x
  rw [MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0), MulChar.one_apply x.isUnit]
  have hcop : Nat.Coprime (x : ZMod d).val d := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact x.isUnit
  have hsq : jacobiSym ((x : ZMod d).val : ℤ) d ^ 2 = 1 :=
    jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop)
  change ((jacobiSym ((x : ZMod d).val : ℤ) d : ℂ) ^ 2) = 1
  exact_mod_cast hsq

/-- If `d₂` is odd squarefree with `q₁ < d₂`, then for any character `χ₁` mod `q₁`,
the product `changeLevel χ₁ * changeLevel (jacobiChar d₂)` mod `q₁ * d₂` is nontrivial. -/
lemma jacobiChar_prod_ne_one {q₁ d₂ : ℕ} [NeZero q₁] (hd₂_sf : Squarefree d₂)
    (hd₂_odd : Odd d₂) (hd₂_gt : q₁ < d₂) (χ₁ : DirichletCharacter ℂ q₁) :
    let hd₂ : 1 < d₂ := by have := NeZero.pos q₁; omega
    DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
      DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) (jacobiChar d₂ hd₂) ≠ 1 := by
  intro hd₂ hEq
  have hq₁pos : 0 < q₁ := NeZero.pos q₁
  have hd₂pos : 0 < d₂ := by omega
  have hndvd : ¬ d₂ ∣ q₁ := fun h => by have := Nat.le_of_dvd hq₁pos h; omega
  -- Find a prime p ∣ d₂ with p ∤ q₁
  have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ d₂ ∧ ¬ p ∣ q₁ := by
    by_contra hall
    push Not at hall
    have hprod : d₂ = ∏ p ∈ d₂.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd₂_sf).symm
    have hdvd : d₂ ∣ q₁ := by
      rw [hprod]
      refine Finset.prod_primes_dvd q₁ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)) ?_
      intro p hp
      exact hall p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact hndvd hdvd
  obtain ⟨p, hp, hpd₂, hnpq₁⟩ := hex_p
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h; subst h; obtain ⟨k, hk⟩ := hpd₂; obtain ⟨m, hm⟩ := hd₂_odd; omega
  obtain ⟨d', hd'⟩ := hpd₂
  have hnpd' : ¬ p ∣ d' := by
    intro h
    have hsq : p * p ∣ d₂ := by rw [hd']; exact mul_dvd_mul_left p h
    exact hp.not_isUnit (hd₂_sf p hsq)
  have hcop_rest : Nat.Coprime p (q₁ * d') :=
    (hp.coprime_iff_not_dvd.mpr hnpq₁).mul_right (hp.coprime_iff_not_dvd.mpr hnpd')
  obtain ⟨r, hleg, hrcop⟩ := exists_legendreSym_eq_neg_one p hp2
  let crt := Nat.chineseRemainder hcop_rest r 1
  set m : ℕ := crt.1
  have hm_p : m ≡ r [MOD p] := crt.2.1
  have hm_rest : m ≡ 1 [MOD q₁ * d'] := crt.2.2
  have hm_q1 : m ≡ 1 [MOD q₁] := hm_rest.of_dvd (dvd_mul_right q₁ d')
  have hm_d' : m ≡ 1 [MOD d'] := hm_rest.of_dvd (dvd_mul_left d' q₁)
  have hm_cop_p : Nat.Coprime m p := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq hm_p]; exact hrcop
  have hm_cop_rest : Nat.Coprime m (q₁ * d') := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq hm_rest]; simp
  have hm_cop_all : Nat.Coprime m (q₁ * d₂) := by
    rw [hd', show q₁ * (p * d') = p * (q₁ * d') by ring]
    exact hm_cop_p.mul_right hm_cop_rest
  have hunit : IsUnit ((m : ℕ) : ZMod (q₁ * d₂)) :=
    (ZMod.isUnit_iff_coprime m (q₁ * d₂)).mpr hm_cop_all
  have heval := congrFun (congrArg DFunLike.coe hEq) ((m : ℕ) : ZMod (q₁ * d₂))
  have hmeq : ((m : ℕ) : ZMod (q₁ * d₂)) = (hunit.unit : ZMod (q₁ * d₂)) := hunit.unit_spec.symm
  rw [MulChar.mul_apply, MulChar.one_apply hunit, hmeq,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ d₂) hunit.unit,
    DirichletCharacter.changeLevel_eq_cast_of_dvd (jacobiChar d₂ hd₂) (dvd_mul_left d₂ q₁) hunit.unit,
    ← hmeq] at heval
  have hcast1 : (ZMod.cast (m : ZMod (q₁ * d₂)) : ZMod q₁) = (1 : ZMod q₁) := by
    rw [ZMod.cast_natCast (dvd_mul_right q₁ d₂), ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hm_q1
  have hcast2 : (ZMod.cast (m : ZMod (q₁ * d₂)) : ZMod d₂) = (m : ZMod d₂) :=
    ZMod.cast_natCast (dvd_mul_left d₂ q₁) m
  rw [hcast1, hcast2, map_one, one_mul, jacobiChar_apply_nat] at heval
  have hjac : jacobiSym (m : ℤ) d₂ = -1 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hd'ne : d' ≠ 0 := by intro h; rw [h, mul_zero] at hd'; omega
    have : NeZero d' := ⟨hd'ne⟩
    rw [hd', jacobiSym.mul_right]
    have hjp : jacobiSym (m : ℤ) p = -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      have hmod : ((m : ℤ) % (p : ℤ)) = ((r : ℤ) % (p : ℤ)) := by
        exact_mod_cast hm_p
      rw [legendreSym.mod, hmod, ← legendreSym.mod, hleg]
    have hjd' : jacobiSym (m : ℤ) d' = 1 := by
      have hmod : ((m : ℤ) % (d' : ℤ)) = ((1 : ℤ) % (d' : ℤ)) := by
        exact_mod_cast hm_d'
      rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
    rw [hjp, hjd']; ring
  rw [hjac] at heval
  norm_num at heval

lemma jacobiChar_ne_one {d : ℕ} (hd_sf : Squarefree d) (hd_odd : Odd d) (hd_gt : 1 < d) :
    jacobiChar d hd_gt ≠ 1 := by
  have h := jacobiChar_prod_ne_one (q₁ := 1) hd_sf hd_odd hd_gt (1 : DirichletCharacter ℂ 1)
  intro heq
  apply h
  simp [heq]

set_option maxHeartbeats 600000 in
theorem siegel_family (good : ℕ → Prop) (char : (q : ℕ) → DirichletCharacter ℂ q)
    (hpos : ∀ q, good q → 1 < q)
    (hne : ∀ q, good q → char q ≠ 1)
    (hsq : ∀ q, good q → char q ^ 2 = 1)
    (hprod : ∀ q₁ q₂, 0 < q₁ → good q₂ → 8 * q₁ < q₂ →
      ∀ χ₁ : DirichletCharacter ℂ q₁,
        DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) (char q₂) ≠ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], good q →
      C * (q : ℝ) ^ (-ε) ≤ (DirichletCharacter.LFunction (char q) 1).re := by
  classical
  obtain ⟨C₁, hC₁ge, hEst⟩ := estermann_ineq
  set η : ℝ := min (1 / 8) (ε / 16)
  have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
  have hηle8 : η ≤ 1 / 8 := min_le_left _ _
  have hηle16 : η ≤ ε / 16 := min_le_right _ _
  -- Step 1: Produce a fixed anchor (q₁, χ₁, β) with F(β) ≤ 0 for all d₂ > q₁
  have hAnchor : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ),
      χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ 1 - η ≤ β ∧ β < 1 ∧
      ∀ (d₂ : ℕ) [NeZero d₂], good d₂ → 8 * q₁ < d₂ →
        letI : NeZero (q₁ * d₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne d₂)⟩
        let χ₃ : DirichletCharacter ℂ (q₁ * d₂) :=
          DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) (char d₂)
        (riemannZeta (β : ℂ) * DirichletCharacter.LFunction χ₁ (β : ℂ) *
          DirichletCharacter.LFunction (char d₂) (β : ℂ) *
          DirichletCharacter.LFunction χ₃ (β : ℂ)).re ≤ 0 := by
    by_cases hex : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ),
        χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ 1 - η ≤ β ∧ β < 1 ∧
        DirichletCharacter.LFunction χ₁ (β : ℂ) = 0
    · obtain ⟨q₁, hnz, χ₁, β, hχ₁, hχ₁₂, hβl, hβu, hzero⟩ := hex
      refine ⟨q₁, hnz, χ₁, β, hχ₁, hχ₁₂, hβl, hβu, fun d₂ _ _ _ => ?_⟩
      simp [hzero]
    · push Not at hex
      set t₀ : ℝ := 1 - η
      have hall_pos : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
          χ ≠ 1 → χ ^ 2 = 1 → 0 < (DirichletCharacter.LFunction χ (t₀ : ℂ)).re := by
        intro q _ χ hχ hχ2
        have hpos1 : 0 < (DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)).re :=
          LFunction_re_pos_of_one_le hχ hχ2 le_rfl
        have hne : ∀ t ∈ Set.Icc t₀ 1, (DirichletCharacter.LFunction χ (t : ℂ)).re ≠ 0 := by
          intro t ht hzero
          have him : (DirichletCharacter.LFunction χ (t : ℂ)).im = 0 :=
            LFunction_im_eq_zero_of_real hχ hχ2 (by dsimp only [t₀] at ht; linarith [ht.1])
          have h0 : DirichletCharacter.LFunction χ (t : ℂ) = 0 := Complex.ext hzero him
          rcases lt_or_eq_of_le ht.2 with hlt | rfl
          · exact hex q inferInstance χ t hχ hχ2 ht.1 hlt h0
          · exact absurd hzero hpos1.ne'
        by_contra hle
        push Not at hle
        have hlt : (DirichletCharacter.LFunction χ (t₀ : ℂ)).re < 0 :=
          lt_of_le_of_ne hle (hne t₀ ⟨le_rfl, by dsimp only [t₀]; linarith⟩)
        let g : ℝ → ℝ := fun t => (DirichletCharacter.LFunction χ (t : ℂ)).re
        have hcont : Continuous g :=
          Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
        obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by dsimp only [t₀]; linarith : t₀ ≤ 1)
          hcont.continuousOn ⟨hlt.le, hpos1.le⟩
        exact hne t ht hgt
      have h3sf : Squarefree 3 := (Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree
      have h3odd : Odd 3 := ⟨1, rfl⟩
      have h3gt : 1 < 3 := by omega
      have hχ1 : jacobiChar 3 h3gt ≠ 1 := jacobiChar_ne_one h3sf h3odd h3gt
      have hχ12 : jacobiChar 3 h3gt ^ 2 = 1 := jacobiChar_sq_eq_one 3 h3gt
      refine ⟨3, inferInstance, jacobiChar 3 h3gt, t₀, hχ1, hχ12, le_rfl, by dsimp only [t₀]; linarith, ?_⟩
      intro d₂ _ hgood hgt
      have : NeZero (3 * d₂) := ⟨by omega⟩
      dsimp only
      let χ₃ : DirichletCharacter ℂ (3 * d₂) :=
        DirichletCharacter.changeLevel (dvd_mul_right 3 d₂) (jacobiChar 3 h3gt) *
        DirichletCharacter.changeLevel (dvd_mul_left d₂ 3) (char d₂)
      have hχ2 : char d₂ ≠ 1 := hne d₂ hgood
      have hχ22 : char d₂ ^ 2 = 1 := hsq d₂ hgood
      have hχ3 : χ₃ ≠ 1 := hprod _ _ (NeZero.pos _) hgood hgt (jacobiChar 3 h3gt)
      have hχ32 : χ₃ ^ 2 = 1 := by
        dsimp only [χ₃]
        rw [mul_pow, ← map_pow, ← map_pow, hχ12, hχ22, map_one, map_one, one_mul]
      have ⟨hzim, hzre⟩ := riemannZeta_neg_of_Ioo (x := t₀) (by dsimp only [t₀]; linarith) (by dsimp only [t₀]; linarith)
      have hi1 := LFunction_im_eq_zero_of_real hχ1 hχ12 (x := t₀) (by dsimp only [t₀]; linarith)
      have hi2 := LFunction_im_eq_zero_of_real hχ2 hχ22 (x := t₀) (by dsimp only [t₀]; linarith)
      have hi3 := LFunction_im_eq_zero_of_real hχ3 hχ32 (x := t₀) (by dsimp only [t₀]; linarith)
      have hr1 := hall_pos (jacobiChar 3 h3gt) hχ1 hχ12
      have hr2 := hall_pos (char d₂) hχ2 hχ22
      have hr3 := hall_pos χ₃ hχ3 hχ32
      have hre_prod : (riemannZeta (t₀ : ℂ) *
          DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ) *
          DirichletCharacter.LFunction (char d₂) (t₀ : ℂ) *
          DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re =
          (riemannZeta (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction (char d₂) (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re := by
        simp [Complex.mul_re, Complex.mul_im, hzim, hi1, hi2, hi3]
      change (riemannZeta (t₀ : ℂ) * DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ) *
        DirichletCharacter.LFunction (char d₂) (t₀ : ℂ) *
        DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re ≤ 0
      rw [hre_prod]
      have hpos123 : 0 < (DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction (char d₂) (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re := by positivity
      nlinarith
  obtain ⟨q₁, hnz₁, χ₁, β, hχ₁, hχ₁₂, hβl, hβu, hFneg⟩ := hAnchor
  have hL1pos : 0 < (DirichletCharacter.LFunction χ₁ 1).re := by
    simpa using LFunction_re_pos_of_one_le hχ₁ hχ₁₂ (x := 1) le_rfl
  let K_exp : ℝ := Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * (3 + 2 / ε) * (q₁ : ℝ) ^ ε *
    (DirichletCharacter.LFunction χ₁ 1).re
  have hKpos : 0 < K_exp := by
    have hq1pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₁)
    positivity
  let c_big : ℝ := (1 - β) / (2 * K_exp)
  have hcbig_pos : 0 < c_big := div_pos (by linarith) (by positivity)
  have hbig : ∀ (d₂ : ℕ) [NeZero d₂], good d₂ → 8 * q₁ < d₂ →
      c_big * (d₂ : ℝ) ^ (-ε) ≤ (DirichletCharacter.LFunction (char d₂) 1).re := by
    intro d₂ _ hgood hgt
    have : NeZero (q₁ * d₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne d₂)⟩
    let χ₂ := char d₂
    have hχ₂ : χ₂ ≠ 1 := hne d₂ hgood
    have hχ₂₂ : χ₂ ^ 2 = 1 := hsq d₂ hgood
    let χ₃ : DirichletCharacter ℂ (q₁ * d₂) :=
      DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
      DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂
    have hχ₃ : χ₃ ≠ 1 := hprod _ _ (NeZero.pos _) hgood hgt χ₁
    have hχ₃₂ : χ₃ ^ 2 = 1 := by
      dsimp only [χ₃]
      rw [mul_pow, ← map_pow, ← map_pow, hχ₁₂, hχ₂₂, map_one, map_one, one_mul]
    set Q : ℝ := (q₁ * d₂ : ℝ)
    have hQge1 : 1 ≤ Q := by
      have h1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast NeZero.pos q₁
      have h2 : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ d₂)
      dsimp only [Q]; nlinarith
    have hA_ge : (1 : ℝ) ≤ 8 * C₁ * Q ^ 2 := by nlinarith
    have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      linarith
    have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith
    set R : ℝ := Real.log (8 * C₁ * Q ^ 2) / Real.log (4 / 3 : ℝ)
    have hRnn : 0 ≤ R := div_nonneg (Real.log_nonneg hA_ge) hlog43_pos.le
    set M : ℕ := Nat.ceil R + 1
    have hM1 : 1 ≤ M := by omega
    have hMge : R ≤ (M : ℝ) := by
      have := Nat.le_ceil R
      dsimp only [M]; push_cast; linarith
    have hMle : (M : ℝ) ≤ R + 2 := by
      have hlt : (Nat.ceil R : ℝ) < R + 1 := Nat.ceil_lt_add_one hRnn
      dsimp only [M]; push_cast; linarith
    have htail : 4 * C₁ * Q ^ 2 * ((3 / 4 : ℝ) ^ M) ≤ 1 / 2 := by
      have hpow : (8 * C₁ * Q ^ 2) ≤ (4 / 3 : ℝ) ^ M := by
        rw [← Real.rpow_natCast (4 / 3 : ℝ) M]
        have h1 : Real.log (8 * C₁ * Q ^ 2) ≤ (M : ℝ) * Real.log (4 / 3 : ℝ) := by
          have := mul_le_mul_of_nonneg_right hMge hlog43_pos.le
          rwa [div_mul_cancel₀ _ hlog43_pos.ne'] at this
        have h2 : Real.exp (Real.log (8 * C₁ * Q ^ 2)) ≤ Real.exp ((M : ℝ) * Real.log (4 / 3 : ℝ)) :=
          Real.exp_le_exp.mpr h1
        rw [Real.exp_log (by linarith)] at h2
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
        simpa [mul_comm] using h2
      have hinv : (3 / 4 : ℝ) ^ M = ((4 / 3 : ℝ) ^ M)⁻¹ := by
        rw [← inv_pow]; norm_num
      rw [hinv, mul_inv_le_iff₀ (by positivity)]
      linarith
    have hEstM := hEst χ₁ χ₂ hχ₁ hχ₂ hχ₁₂ hχ₂₂ hχ₃ β (by linarith) hβu M hM1
    have hF0 := hFneg d₂ hgood hgt
    have hhalf : (1 / 2 : ℝ) ≤
        (DirichletCharacter.LFunction χ₁ 1 * DirichletCharacter.LFunction χ₂ 1 *
          DirichletCharacter.LFunction χ₃ 1).re * ((2 - β) ^ M) / (1 - β) := by
      dsimp only [Q] at htail
      linarith
    have hi1 : (DirichletCharacter.LFunction χ₁ 1).im = 0 := by
      simpa using LFunction_im_eq_zero_of_real hχ₁ hχ₁₂ one_pos
    have hi2 : (DirichletCharacter.LFunction χ₂ 1).im = 0 := by
      simpa using LFunction_im_eq_zero_of_real hχ₂ hχ₂₂ one_pos
    have hi3 : (DirichletCharacter.LFunction χ₃ 1).im = 0 := by
      simpa using LFunction_im_eq_zero_of_real hχ₃ hχ₃₂ one_pos
    have hlam_re : (DirichletCharacter.LFunction χ₁ 1 * DirichletCharacter.LFunction χ₂ 1 *
        DirichletCharacter.LFunction χ₃ 1).re =
        (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
        (DirichletCharacter.LFunction χ₃ 1).re := by
      simp [Complex.mul_re, Complex.mul_im, hi1, hi2, hi3]
    rw [hlam_re] at hhalf
    have hL3le : (DirichletCharacter.LFunction χ₃ 1).re ≤ (3 + 2 / ε) * Q ^ (ε / 2) := by
      have h1 : (DirichletCharacter.LFunction χ₃ 1).re ≤ 3 + Real.log Q := by
        have hnorm := norm_LFunction_one_le χ₃ hχ₃
        push_cast at hnorm
        exact (Complex.re_le_norm _).trans hnorm
      have hlogQ : Real.log Q ≤ (2 / ε) * Q ^ (ε / 2) := by
        have hQpos : 0 < Q := by linarith
        have hstep := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hQpos (ε / 2))
        rw [Real.log_rpow hQpos] at hstep
        have h2 : (ε / 2) * Real.log Q ≤ Q ^ (ε / 2) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / ε)
        have hcancel : (2 / ε) * ((ε / 2) * Real.log Q) = Real.log Q := by field_simp
        linarith
      have hQpow_ge1 : 1 ≤ Q ^ (ε / 2) := Real.one_le_rpow hQge1 (by positivity)
      nlinarith
    have hpowM : (2 - β) ^ M ≤ Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * Q ^ (ε / 2) := by
      have h2β : 2 - β ≤ Real.exp η := by
        have := Real.add_one_le_exp η
        linarith
      have h1 : (2 - β) ^ M ≤ Real.exp (η * (M : ℝ)) := by
        calc (2 - β) ^ M ≤ (Real.exp η) ^ M := pow_le_pow_left₀ (by linarith) h2β M
          _ = Real.exp ((M : ℝ) * η) := (Real.exp_nat_mul η M).symm
          _ = Real.exp (η * (M : ℝ)) := by ring_nf
      have h2 : η * (M : ℝ) ≤ 2 * η + 4 * η * Real.log (8 * C₁ * Q ^ 2) := by
        have hRle : R ≤ 4 * Real.log (8 * C₁ * Q ^ 2) := by
          dsimp only [R]
          rw [div_le_iff₀ hlog43_pos]
          have hln : 0 ≤ Real.log (8 * C₁ * Q ^ 2) := Real.log_nonneg hA_ge
          nlinarith
        nlinarith
      have h3 : Real.exp (η * (M : ℝ)) ≤ Real.exp (2 * η) * (8 * C₁ * Q ^ 2) ^ (4 * η) := by
        calc Real.exp (η * (M : ℝ))
            ≤ Real.exp (2 * η + 4 * η * Real.log (8 * C₁ * Q ^ 2)) := Real.exp_le_exp.mpr h2
          _ = Real.exp (2 * η) * Real.exp (Real.log (8 * C₁ * Q ^ 2) * (4 * η)) := by
              rw [Real.exp_add]; ring_nf
          _ = Real.exp (2 * η) * (8 * C₁ * Q ^ 2) ^ (4 * η) := by
              rw [Real.rpow_def_of_pos (by linarith)]
      have h4 : (8 * C₁ * Q ^ 2) ^ (4 * η) ≤ (8 * C₁) ^ (4 * η) * Q ^ (ε / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show Q ^ 2 = Q ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hQge1 (by linarith)
      calc (2 - β) ^ M ≤ Real.exp (η * (M : ℝ)) := h1
        _ ≤ Real.exp (2 * η) * (8 * C₁ * Q ^ 2) ^ (4 * η) := h3
        _ ≤ Real.exp (2 * η) * ((8 * C₁) ^ (4 * η) * Q ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * Q ^ (ε / 2) := by ring
    have hL2pos : 0 < (DirichletCharacter.LFunction χ₂ 1).re := by
      simpa using LFunction_re_pos_of_one_le hχ₂ hχ₂₂ (x := 1) le_rfl
    have hL3pos : 0 < (DirichletCharacter.LFunction χ₃ 1).re := by
      simpa using LFunction_re_pos_of_one_le hχ₃ hχ₃₂ (x := 1) le_rfl
    have hQpow : Q ^ (ε / 2) * Q ^ (ε / 2) = (q₁ : ℝ) ^ ε * (d₂ : ℝ) ^ ε := by
      rw [← Real.rpow_add (by linarith), show ε / 2 + ε / 2 = ε by ring]
      dsimp only [Q]
      exact Real.mul_rpow (by positivity) (by positivity)
    have hprod_le : (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
        (DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M ≤
        (DirichletCharacter.LFunction χ₂ 1).re * K_exp * (d₂ : ℝ) ^ ε := by
      have hmul := mul_le_mul hL3le hpowM (pow_nonneg (by linarith) M) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (mul_pos hL1pos hL2pos).le
      calc (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
            (DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M
          = ((DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re) *
            ((DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M) := by ring
        _ ≤ ((DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re) *
            (((3 + 2 / ε) * Q ^ (ε / 2)) * (Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * Q ^ (ε / 2))) := hmul2
        _ = (DirichletCharacter.LFunction χ₂ 1).re *
            (Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * (3 + 2 / ε) *
              (DirichletCharacter.LFunction χ₁ 1).re) * (Q ^ (ε / 2) * Q ^ (ε / 2)) := by ring
        _ = (DirichletCharacter.LFunction χ₂ 1).re * K_exp * (d₂ : ℝ) ^ ε := by
            rw [hQpow]; dsimp only [K_exp]; ring
    have h1β : 0 < 1 - β := by linarith
    have hhalf' : (1 - β) / 2 ≤ (DirichletCharacter.LFunction χ₂ 1).re * K_exp * (d₂ : ℝ) ^ ε := by
      have hstep : (1 - β) / 2 ≤ (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
          (DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M := by
        rw [le_div_iff₀ h1β] at hhalf; linarith
      exact hstep.trans hprod_le
    rw [Real.rpow_neg (by positivity)]
    have hd2pow := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos d₂) : (0 : ℝ) < d₂) ε
    dsimp only [c_big]
    rw [mul_inv_le_iff₀ hd2pow, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K_exp)]
    linarith
  let smallSet : Finset ℕ := (Finset.Icc 2 (8 * q₁)).filter good
  let vals : Finset ℝ := insert c_big (smallSet.attach.image fun (d : {x // x ∈ smallSet}) =>
    letI : NeZero d.1 := ⟨by have := hpos d.1 (Finset.mem_filter.mp d.2).2; omega⟩
    (DirichletCharacter.LFunction (char d.1) 1).re * (d.1 : ℝ) ^ ε)
  have hvals_ne : vals.Nonempty := Finset.insert_nonempty _ _
  let C : ℝ := vals.min' hvals_ne
  have hCpos : 0 < C := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact hcbig_pos
    · rw [Finset.mem_image] at hv
      obtain ⟨⟨d, hd_mem⟩, _, rfl⟩ := hv
      obtain ⟨hd_icc, hgood⟩ := Finset.mem_filter.mp hd_mem
      have hd1 : 1 < d := by rw [Finset.mem_Icc] at hd_icc; omega
      have : NeZero d := ⟨by omega⟩
      have hpos : 0 < (DirichletCharacter.LFunction (char d) 1).re := by
        simpa using LFunction_re_pos_of_one_le (hne d hgood)
          (hsq d hgood) (x := 1) le_rfl
      have hdpos : (0 : ℝ) < (d : ℝ) ^ ε := by positivity
      exact mul_pos hpos hdpos
  refine ⟨C, hCpos, fun d _ hgood => ?_⟩
  by_cases hle : d ≤ 8 * q₁
  · have hmem_small : d ∈ smallSet := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos d hgood, hle⟩, hgood⟩
    have hmem_vals : (DirichletCharacter.LFunction (char d) 1).re * (d : ℝ) ^ ε ∈ vals := by
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      exact ⟨⟨d, hmem_small⟩, Finset.mem_attach _ _, rfl⟩
    have hCle : C ≤ (DirichletCharacter.LFunction (char d) 1).re * (d : ℝ) ^ ε :=
      Finset.min'_le vals _ hmem_vals
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    rw [Real.rpow_neg hdpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hdpos _)]
    exact hCle
  · have hCle : C ≤ c_big := Finset.min'_le vals c_big (Finset.mem_insert_self _ _)
    exact (mul_le_mul_of_nonneg_right hCle (by positivity)).trans
      (hbig d hgood (by omega))

/-- Dirichlet hyperbola limit: `(1/X) ∑_{n=1}^X (1 * χ)(n) → L(1, χ)`. -/
theorem tendsto_conv_one_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (_hχ2 : χ ^ 2 = 1) :
    Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) / (X : ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
  -- Step 1: Partial sums ∑_{k=1}^N (χ k).re / k converge to L(1, χ).re
  have hpart_lim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (χ k).re / (k : ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
    have hL1 := LFunction_eq_abel_tsum χ hχ (s := 1) (by simp)
    have hsum : Summable (fun n : ℕ => (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))) := by
      have htele : HasSum (fun n : ℕ => ((n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹)) 1 := by
        simpa using hasSum_inv_sub_inv_shift 0
      refine Summable.of_norm_bounded (htele.summable.mul_left (q : ℝ)) fun n => ?_
      rw [norm_mul]
      have h1 := norm_char_partialSum_le χ hχ (n + 1)
      have h2 : ‖((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ))‖ =
          ((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹) := by
        rw [cpow_neg_one, cpow_neg_one, ← ofReal_natCast, ← ofReal_natCast, ← ofReal_inv,
          ← ofReal_inv, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (by positivity) (by push_cast; linarith)))]
        push_cast; rfl
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith)))
    have hlim_abel : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ))))
        atTop (𝓝 (DirichletCharacter.LFunction χ 1)) := by
      rw [hL1]; exact hsum.hasSum.tendsto_sum_nat
    have hrem : Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun N : ℕ => (q : ℝ) * (((N + 1 : ℕ) : ℝ)⁻¹))
        (fun _ => norm_nonneg _) (fun N => ?_) ?_
      · rw [norm_mul, cpow_neg_one, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ N) (by positivity)
      · have hinv : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using hinv.const_mul (q : ℝ)
    have hlimC : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, χ k * ((k : ℂ) ^ (-(1 : ℂ))))
        atTop (𝓝 (DirichletCharacter.LFunction χ 1)) := by
      have hadd := hlim_abel.add hrem
      rw [add_zero] at hadd
      refine hadd.congr fun N => ?_
      rw [abel_partial_sum χ 1 N]; ring
    have hlimR := (Complex.continuous_re.tendsto _).comp hlimC
    refine hlimR.congr fun N => ?_
    dsimp only [Function.comp_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cpow_neg_one, ← ofReal_natCast, ← ofReal_inv, mul_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero, div_eq_mul_inv]
  -- Step 2: Compose with Nat.sqrt
  have hsqrt_lim : Tendsto (fun X : ℕ => ∑ k ∈ Finset.Icc 1 (Nat.sqrt X), (χ k).re / (k : ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
    refine hpart_lim.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * b, fun n hn => ?_⟩
    exact Nat.le_sqrt.mpr hn
  -- Step 3: Show difference tends to 0 via Dirichlet hyperbola identity
  suffices hdiff : Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) / (X : ℝ) -
      ∑ k ∈ Finset.Icc 1 (Nat.sqrt X), (χ k).re / (k : ℝ)) atTop (𝓝 0) by
    have := hsqrt_lim.add hdiff
    rw [add_zero] at this
    exact this.congr fun X => by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun X : ℕ => ((2 * (q : ℝ) + 1) * (Nat.sqrt X : ℝ)) / (X : ℝ))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    set D := Nat.sqrt X
    have hDX : D ≤ X := Nat.sqrt_le_self X
    have hswap : (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) =
        ∑ k ∈ Finset.Icc 1 X, ((X / k : ℕ) : ℝ) * (χ k).re := by
      have h1 : (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) =
          ∑ p ∈ (Finset.Icc 1 X).sigma (fun n => n.divisors), (χ p.2).re :=
        Finset.sum_sigma' (Finset.Icc 1 X) (fun n => n.divisors) (fun _ k => (χ k).re)
      have h2 : (∑ k ∈ Finset.Icc 1 X, ((X / k : ℕ) : ℝ) * (χ k).re) =
          ∑ q ∈ (Finset.Icc 1 X).sigma (fun k => Finset.Icc 1 (X / k)), (χ q.1).re := by
        rw [← Finset.sum_sigma' (Finset.Icc 1 X) (fun k => Finset.Icc 1 (X / k)) (fun k _ => (χ k).re)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      rw [h1, h2]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨hn1, hnX⟩, ⟨hdvd, hn0⟩⟩ := hp
        have hkpos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hkle : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdvd
        exact ⟨⟨hkpos, le_trans hkle hnX⟩,
          ⟨Nat.div_pos hkle hkpos, Nat.div_le_div_right hnX⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
        rcases p₁ with ⟨n₁, k₁⟩; rcases p₂ with ⟨n₂, k₂⟩
        dsimp only at hp₁ hp₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨rfl, hdiv⟩ := heq
        have heq_n : n₁ = n₂ := by
          rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
        subst heq_n; rfl
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        obtain ⟨⟨hk1, hkX⟩, ⟨hm1, hmX⟩⟩ := hp
        have hmul_le : p.1 * p.2 ≤ X := by
          calc p.1 * p.2 ≤ p.1 * (X / p.1) := Nat.mul_le_mul_left p.1 hmX
            _ ≤ X := Nat.mul_div_le X p.1
        refine ⟨⟨p.1 * p.2, p.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨⟨by nlinarith, hmul_le⟩, dvd_mul_right _ _, by nlinarith⟩
        · have hdiv : p.1 * p.2 / p.1 = p.2 := Nat.mul_div_cancel_left p.2 hk1
          rcases p with ⟨a, b⟩; dsimp only at hdiv ⊢; rw [hdiv]
      · intro _ _; rfl
    have hsplit_k : Finset.Icc 1 X = Finset.Icc 1 D ∪ Finset.Ioc D X := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D X) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hswap, hsplit_k, Finset.sum_union hdisj]
    have hpart1 : |∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re| ≤ (D : ℝ) := by
      calc |∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re|
          ≤ ∑ k ∈ Finset.Icc 1 D, |(((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 D, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Icc] at hk
            rw [abs_mul]
            have hχ1 : |(χ k).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
            have hfrac : |((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)| ≤ 1 := by
              have hle : ((X / k : ℕ) : ℝ) * (k : ℝ) ≤ (X : ℝ) := by
                exact_mod_cast Nat.div_mul_le_self X k
              have hlt : (X : ℝ) < (((X / k : ℕ) : ℝ) + 1) * (k : ℝ) := by
                have := Nat.lt_mul_div_succ X (by omega : 0 < k)
                have : X < (X / k + 1) * k := by linarith [mul_comm k (X / k + 1)]
                exact_mod_cast this
              have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
              have hdiv_ge : ((X / k : ℕ) : ℝ) ≤ (X : ℝ) / (k : ℝ) := (le_div_iff₀ hkpos).mpr hle
              have hdiv_lt : (X : ℝ) / (k : ℝ) < ((X / k : ℕ) : ℝ) + 1 := (div_lt_iff₀ hkpos).mpr hlt
              rw [abs_le]
              constructor <;> linarith
            exact mul_le_one₀ hfrac (abs_nonneg _) hχ1
        _ = (D : ℝ) := by simp [Nat.card_Icc]
    have hpart2 : |∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re| ≤ 2 * (q : ℝ) * (D : ℝ) := by
      have hswap2 : (∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re) =
          ∑ m ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Ioc D (X / m), (χ k).re := by
        have hl : (∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re) =
            ∑ p ∈ (Finset.Ioc D X).sigma (fun k => Finset.Icc 1 (X / k)), (χ p.1).re := by
          rw [← Finset.sum_sigma' (Finset.Ioc D X) (fun k => Finset.Icc 1 (X / k)) (fun k _ => (χ k).re)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        have hr : (∑ m ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Ioc D (X / m), (χ k).re) =
            ∑ p ∈ (Finset.Icc 1 D).sigma (fun m => Finset.Ioc D (X / m)), (χ p.2).re :=
          Finset.sum_sigma' (Finset.Icc 1 D) (fun m => Finset.Ioc D (X / m)) (fun _ k => (χ k).re)
        rw [hl, hr]
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
          obtain ⟨⟨hkD, hkX⟩, ⟨hm1, hmX⟩⟩ := hp
          have hkm : p.1 * p.2 ≤ X := (Nat.mul_le_mul_left p.1 hmX).trans (Nat.mul_div_le X p.1)
          have hDsq : X < (D + 1) * (D + 1) := Nat.lt_succ_sqrt X
          have hmD : p.2 ≤ D := by nlinarith
          have hkXm : p.1 ≤ X / p.2 := (Nat.le_div_iff_mul_le (by omega)).mpr hkm
          exact ⟨⟨hm1, hmD⟩, ⟨hkD, hkXm⟩⟩
        · intro p₁ _ p₂ _ heq
          rcases p₁ with ⟨k₁, m₁⟩; rcases p₂ with ⟨k₂, m₂⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          obtain ⟨rfl, rfl⟩ := heq; rfl
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hp
          obtain ⟨⟨hm1, hmD⟩, ⟨hkD, hkXm⟩⟩ := hp
          have hmk : p.2 * p.1 ≤ X := (Nat.mul_le_mul_right p.1 hkXm).trans (Nat.div_mul_le_self X p.1)
          have hkX : p.2 ≤ X := by nlinarith
          have hmXk : p.1 ≤ X / p.2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          exact ⟨⟨p.2, p.1⟩, by simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc]; exact ⟨⟨hkD, hkX⟩, ⟨hm1, hmXk⟩⟩, rfl⟩
        · intro _ _; rfl
      rw [hswap2]
      calc |∑ m ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Ioc D (X / m), (χ k).re|
          ≤ ∑ m ∈ Finset.Icc 1 D, |∑ k ∈ Finset.Ioc D (X / m), (χ k).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 D, (2 * (q : ℝ)) := by
            refine Finset.sum_le_sum fun m _ => ?_
            by_cases hle : D ≤ X / m
            · have hdiff_sum : ∑ k ∈ Finset.Ioc D (X / m), (χ k).re =
                  (∑ k ∈ Finset.Icc 1 (X / m), χ k - ∑ k ∈ Finset.Icc 1 D, χ k).re := by
                rw [sub_re, Complex.re_sum, Complex.re_sum]
                have hun : Finset.Icc 1 (X / m) = Finset.Icc 1 D ∪ Finset.Ioc D (X / m) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
                have hdj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D (X / m)) := by
                  rw [Finset.disjoint_left]; intro k h1 h2
                  rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
                rw [hun, Finset.sum_union hdj]; ring
              rw [hdiff_sum]
              calc |(∑ k ∈ Finset.Icc 1 (X / m), χ k - ∑ k ∈ Finset.Icc 1 D, χ k).re|
                  ≤ ‖∑ k ∈ Finset.Icc 1 (X / m), χ k - ∑ k ∈ Finset.Icc 1 D, χ k‖ :=
                    Complex.abs_re_le_norm _
                _ ≤ ‖∑ k ∈ Finset.Icc 1 (X / m), χ k‖ + ‖∑ k ∈ Finset.Icc 1 D, χ k‖ :=
                    norm_sub_le _ _
                _ ≤ (q : ℝ) + (q : ℝ) := add_le_add (norm_char_partialSum_le χ hχ _) (norm_char_partialSum_le χ hχ _)
                _ = 2 * (q : ℝ) := by ring
            · have hemp : Finset.Ioc D (X / m) = ∅ := by
                ext k; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
              rw [hemp, Finset.sum_empty, abs_zero]; positivity
        _ = 2 * (q : ℝ) * (D : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have hrew : ((∑ k ∈ Finset.Icc 1 D, ((X / k : ℕ) : ℝ) * (χ k).re) +
        ∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re) / (X : ℝ) -
        ∑ k ∈ Finset.Icc 1 D, (χ k).re / (k : ℝ) =
        ((∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re) +
          ∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re) / (X : ℝ) := by
      have hmulX : (X : ℝ) * ∑ k ∈ Finset.Icc 1 D, (χ k).re / (k : ℝ) =
          ∑ k ∈ Finset.Icc 1 D, ((X : ℝ) / (k : ℝ)) * (χ k).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsub : ∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re =
          (∑ k ∈ Finset.Icc 1 D, ((X / k : ℕ) : ℝ) * (χ k).re) -
          ∑ k ∈ Finset.Icc 1 D, ((X : ℝ) / (k : ℝ)) * (χ k).re := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsub, ← hmulX]
      field_simp [hXpos.ne']; ring
    rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos hXpos]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    calc |(∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re) +
          ∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re|
        ≤ |∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re| +
          |∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re| := abs_add_le _ _
      _ ≤ (D : ℝ) + 2 * (q : ℝ) * (D : ℝ) := add_le_add hpart1 hpart2
      _ = (2 * (q : ℝ) + 1) * (D : ℝ) := by ring
  · have h0 : Tendsto (fun X : ℕ => (2 * (q : ℝ) + 1) * (Real.sqrt (X : ℝ))⁻¹) atTop (𝓝 0) := by
      have hsq : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul (2 * (q : ℝ) + 1)
    refine squeeze_zero (fun X => by positivity) (fun X => ?_) h0
    by_cases hX : X = 0
    · subst hX; simp
    · have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
      have hle : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (by positivity) hXpos.le, sq]
        exact_mod_cast Nat.sqrt_le X
      have hsqmul : Real.sqrt (X : ℝ) / (X : ℝ) = (Real.sqrt (X : ℝ))⁻¹ := by
        have hsqpos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
        rw [div_eq_iff hXpos.ne', inv_mul_eq_div, eq_div_iff hsqpos.ne', Real.mul_self_sqrt hXpos.le]
      calc ((2 * (q : ℝ) + 1) * (Nat.sqrt X : ℝ)) / (X : ℝ)
          ≤ ((2 * (q : ℝ) + 1) * Real.sqrt (X : ℝ)) / (X : ℝ) := by gcongr
        _ = (2 * (q : ℝ) + 1) * (Real.sqrt (X : ℝ) / (X : ℝ)) := by ring
        _ = (2 * (q : ℝ) + 1) * (Real.sqrt (X : ℝ))⁻¹ := by rw [hsqmul]

end E940.Siegel

end ModSiegel

namespace ChowlaCharacter

open Finset Complex

/-- The Kronecker symbol for discriminant `-4n`, evaluated on natural numbers. -/
def symbol (n r : ℕ) : ℤ :=
  if Even r then 0 else jacobiSym (-(n : ℤ)) r

lemma symbol_mod (n r : ℕ) : symbol n r = symbol n (r % (4 * n)) := by
  have hpar : r % (4 * n) % 2 = r % 2 := Nat.mod_mod_of_dvd _ (by omega)
  by_cases hr : Even r
  · have hr' : Even (r % (4 * n)) := by rwa [Nat.even_iff, hpar, ← Nat.even_iff]
    simp [symbol, hr, hr']
  · have hr' : ¬ Even (r % (4 * n)) := by rwa [Nat.even_iff, hpar, ← Nat.even_iff]
    simpa [symbol, hr, hr'] using
      (jacobiSym.mod_right (-(n : ℤ)) (Nat.not_even_iff_odd.mp hr))

lemma symbol_mul (n r s : ℕ) : symbol n (r * s) = symbol n r * symbol n s := by
  by_cases hr : Even r
  · simp [symbol, hr, hr.mul_right]
  by_cases hs : Even s
  · simp [symbol, hs, hs.mul_left]
  have hrs : ¬ Even (r * s) := Nat.not_even_iff_odd.mpr
    ((Nat.not_even_iff_odd.mp hr).mul (Nat.not_even_iff_odd.mp hs))
  have hr0 : r ≠ 0 := fun h => hr (h ▸ (by decide : Even (0 : ℕ)))
  have hs0 : s ≠ 0 := fun h => hs (h ▸ (by decide : Even (0 : ℕ)))
  simp [symbol, hr, hs, hrs, jacobiSym.mul_right' _ hr0 hs0]

lemma symbol_eq_zero_of_not_coprime {n r : ℕ} (h : ¬ Nat.Coprime r (4*n)) :
    symbol n r = 0 := by
  by_cases hr : Even r
  · simp [symbol, hr]
  have h4 : Nat.Coprime r 4 := by
    have h2 : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      simpa [even_iff_two_dvd] using hr)
    simpa using h2.symm.pow_right 2
  rw [symbol, if_neg hr]
  have hr0 : r ≠ 0 := fun e => hr (e ▸ (by decide : Even (0 : ℕ)))
  have : NeZero r := ⟨hr0⟩
  rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_comm, Int.gcd_neg, Int.gcd_natCast_natCast]
  exact fun e => h (h4.mul_right e)

noncomputable def character (n : ℕ) : DirichletCharacter ℂ (4*n) where
  toFun x := (symbol n x.val : ℂ)
  map_one' := by
    rw [← Nat.cast_one, ZMod.val_natCast, ← symbol_mod]
    simp [symbol]
  map_mul' x y := by
    rw [ZMod.val_mul, ← symbol_mod, symbol_mul, Int.cast_mul]
  map_nonunit' x hx := by
    by_cases hn : n = 0
    · subst n
      change ¬ IsUnit (x : ℤ) at hx
      have hx' : x.natAbs ≠ 1 := fun h => hx (Int.isUnit_iff_natAbs_eq.mpr h)
      have he : symbol 0 x.natAbs = 0 := symbol_eq_zero_of_not_coprime (by simpa using hx')
      change (symbol 0 x.natAbs : ℂ) = 0
      simp [he]
    have : NeZero (4*n) := ⟨by omega⟩
    have hcop : ¬ Nat.Coprime x.val (4*n) := by
      intro h
      apply hx
      simpa using (ZMod.isUnit_iff_coprime x.val (4*n)).mpr h
    simp [symbol_eq_zero_of_not_coprime hcop]

@[simp] lemma character_nat (n r : ℕ) : character n (r : ZMod (4*n)) = (symbol n r : ℂ) := by
  change (symbol n (r : ZMod (4*n)).val : ℂ) = _
  rw [ZMod.val_natCast, ← symbol_mod]

lemma changeLevel_nat {M N : ℕ} (h : M ∣ N) (χ : DirichletCharacter ℂ M)
    {r : ℕ} (hr : Nat.Coprime r N) :
    DirichletCharacter.changeLevel h χ (r : ZMod N) = χ (r : ZMod M) := by
  have hu := (ZMod.isUnit_iff_coprime r N).mpr hr
  rw [← hu.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd, hu.unit_spec,
    ZMod.cast_natCast h]

lemma character_sq (n : ℕ) : character n ^ 2 = 1 := by
  apply MulChar.IsQuadratic.sq_eq_one
  intro x
  change (symbol n x.val : ℂ) = 0 ∨ (symbol n x.val : ℂ) = 1 ∨ (symbol n x.val : ℂ) = -1
  unfold symbol
  split
  · simp
  · rcases jacobiSym.trichotomy (-(n : ℤ)) x.val with hz | ho | hm
    · simp [hz]
    · simp [ho]
    · simp [hm]

lemma character_prime {n p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    character n (p : ZMod (4*n)) = (legendreSym p (-(n : ℤ)) : ℂ) := by
  rw [character_nat, symbol, if_neg (Nat.not_even_iff_odd.mpr ((Fact.out : p.Prime).odd_of_ne_two hp)),
    jacobiSym.legendreSym.to_jacobiSym]

lemma character_ne_one {n : ℕ} (hn : 0 < n) : character n ≠ 1 := by
  intro he
  let r := 4*n - 1
  have hr : Odd r := Nat.odd_iff.mpr (by dsimp [r]; omega)
  have hr3 : r % 4 = 3 := by dsimp [r]; omega
  have hcr : Nat.Coprime r (4*n) := by
    have h : r + 1 = 4*n := by dsimp [r]; omega
    rw [← h]
    simp
  have h4 : jacobiSym 4 r = 1 := jacobiSym.at_four hr
  have hneg : jacobiSym (-1) r = -1 := by
    rw [jacobiSym.at_neg_one hr, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hr3, Nat.odd_iff.mp hr]
  have hmod : (4 * -(n : ℤ)) % (r : ℤ) = (-1 : ℤ) % (r : ℤ) := by
    have hrZ : (r : ℤ) = 4 * (n : ℤ) - 1 := by dsimp [r]; omega
    rw [show 4 * -(n : ℤ) = -1 - r by linarith, Int.sub_emod_right]
  have hj : jacobiSym (-(n : ℤ)) r = -1 := by
    calc
      jacobiSym (-(n : ℤ)) r = jacobiSym 4 r * jacobiSym (-(n : ℤ)) r := by simp [h4]
      _ = jacobiSym (4 * -(n : ℤ)) r := (jacobiSym.mul_left _ _ _).symm
      _ = -1 := (jacobiSym.mod_left' hmod).trans hneg
  have hh := congrArg (fun χ : DirichletCharacter ℂ (4*n) => χ (r : ZMod (4*n))) he
  rw [character_nat, symbol, if_neg (Nat.not_even_iff_odd.mpr hr), hj,
    MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcr)] at hh
  norm_num at hh

end ChowlaCharacter

namespace ChowlaCharacter

open Finset Complex

lemma character_prod_ne_one {n q : ℕ} (hn : n % 4 = 2)
    (hsf : Squarefree n) (hq : 0 < q) (hlt : 2*q < n)
    (χ : DirichletCharacter ℂ q) :
    DirichletCharacter.changeLevel (dvd_mul_right q (4*n)) χ *
      DirichletCharacter.changeLevel (dvd_mul_left (4*n) q) (character n) ≠ 1 := by
  have h2u : 2 * (n/2) = n := by omega
  have husf : Squarefree (n/2) := hsf.squarefree_of_dvd ⟨2, by omega⟩
  have huodd : Odd (n/2) := Nat.odd_iff.mpr (by omega)
  have hex : ∃ p, p.Prime ∧ p ∣ n/2 ∧ ¬ p ∣ q := by
    by_contra! h
    have hdvd : n/2 ∣ q := by
      rw [← Nat.prod_primeFactors_of_squarefree husf]
      exact Finset.prod_primes_dvd q
        (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
        (fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    have := Nat.le_of_dvd hq hdvd
    omega
  obtain ⟨p, hp, hpu, hpq⟩ := hex
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr huodd) (even_iff_two_dvd.mpr hpu)
  have hp4 : ¬ p ∣ 4 := by
    intro h
    apply hp2
    have hp2' := hp.dvd_of_dvd_pow (show p ∣ 2^2 by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2'
  obtain ⟨v, hv⟩ := hpu.trans (show n/2 ∣ n from ⟨2, by omega⟩)
  have hvpos : 0 < v := by
    by_contra! h
    have : v = 0 := by omega
    simp [this] at hv
    omega
  have hpv : ¬ p ∣ v := fun h => hp.not_isUnit (hsf p (by rw [hv]; exact mul_dvd_mul_left p h))
  have hcp : Nat.Coprime p (q * (4*v)) :=
    (hp.coprime_iff_not_dvd.mpr hpq).mul_right
      ((hp.coprime_iff_not_dvd.mpr hp4).mul_right (hp.coprime_iff_not_dvd.mpr hpv))
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha, hca⟩ := E940.Siegel.exists_legendreSym_eq_neg_one p hp2
  let r := (Nat.chineseRemainder hcp a 1).1
  have hra : r ≡ a [MOD p] := (Nat.chineseRemainder hcp a 1).2.1
  have hr1 : r ≡ 1 [MOD q * (4*v)] := (Nat.chineseRemainder hcp a 1).2.2
  have hrq := hr1.of_dvd (dvd_mul_right q (4*v))
  have hrv := hr1.of_dvd (dvd_mul_left (4*v) q)
  have hr4 := hrv.of_dvd (dvd_mul_right 4 v)
  have hr4' : r % 4 = 1 := hr4
  have hro : Odd r := Nat.odd_iff.mpr (by omega)
  have hc : Nat.Coprime r (q * (4*n)) := by
    rw [hv, show q * (4 * (p*v)) = p * (q * (4*v)) by ring]
    apply Nat.Coprime.mul_right
    · rwa [Nat.Coprime, Nat.ModEq.gcd_eq hra]
    · rw [Nat.Coprime, Nat.ModEq.gcd_eq hr1]
      simp
  have hjp : jacobiSym (p : ℤ) r = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hp.odd_of_ne_two hp2) hr4']
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    have hm : (r : ℤ) % (p : ℤ) = (a : ℤ) % (p : ℤ) := by exact_mod_cast hra
    rw [legendreSym.mod, hm, ← legendreSym.mod, ha]
  have hjv : jacobiSym (-(v : ℤ)) r = 1 := by
    have hmod : r % (4*v) = 1 :=
      (show r % (4*v) = 1 % (4*v) from hrv).trans (Nat.mod_eq_of_lt (by omega))
    rw [jacobiSym.mod_right _ hro]
    simp [hmod]
  have hj : jacobiSym (-(n : ℤ)) r = -1 := by
    rw [hv, Nat.cast_mul, neg_mul_eq_mul_neg, jacobiSym.mul_left, hjp, hjv, mul_one]
  have hnq : (r : ZMod q) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hrq
  intro he
  have he' := congrArg (fun ψ : DirichletCharacter ℂ (q*(4*n)) => ψ (r : ZMod (q*(4*n)))) he
  rw [MulChar.mul_apply, changeLevel_nat _ _ hc, changeLevel_nat _ _ hc, hnq,
    map_one, one_mul, character_nat, symbol, if_neg (Nat.not_even_iff_odd.mpr hro), hj,
    MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc)] at he'
  norm_num at he'

noncomputable def family (q : ℕ) : DirichletCharacter ℂ q :=
  if h : 4 * (q/4) = q then h ▸ character (q/4) else 1

@[simp] lemma family_four (n : ℕ) : family (4*n) = character n := by
  have hd : 4 * n / 4 = n := Nat.mul_div_cancel_left n (by decide)
  have transport (a b : ℕ) (e : a = b) (h : 4*a = 4*b) :
      (h ▸ character a) = character b := by subst b; rfl
  unfold family
  rw [dif_pos (congrArg (4 * ·) hd)]
  exact transport _ _ hd _

def goodLevel (q : ℕ) : Prop :=
  ∃ n : ℕ, Squarefree n ∧ n % 4 = 2 ∧ q = 4*n

lemma siegel_squarefree (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero (4*n)], Squarefree n → n % 4 = 2 →
      C * ((4*n : ℕ) : ℝ) ^ (-ε) ≤ (DirichletCharacter.LFunction (character n) 1).re := by
  obtain ⟨C, hC, h⟩ := E940.Siegel.siegel_family goodLevel family
    (fun _ ⟨n, _, hm, eq⟩ => by omega)
    (fun _ ⟨n, _, hm, eq⟩ => by subst eq; simpa using character_ne_one (n := n) (by omega))
    (fun _ ⟨n, _, _, eq⟩ => by subst eq; simpa using character_sq n)
    (by
      rintro q _ hq ⟨n, hsf, hm, rfl⟩ hlt χ
      simpa using character_prod_ne_one hm hsf hq (by omega) χ)
    ε hε
  exact ⟨C, hC, fun n _ hsf hm => by simpa using h (4*n) ⟨n, hsf, hm, rfl⟩⟩

/-- Removing Euler factors for the square part is exactly induction of the character. -/
lemma character_eq_changeLevel {m s n : ℕ} [NeZero (4*n)] (he : s^2 * m = n) :
    character n = DirichletCharacter.changeLevel
      (show 4*m ∣ 4*n from ⟨s^2, by rw [← he]; ring⟩) (character m) := by
  ext x
  let r := (x : (ZMod (4*n))ˣ).val.val
  have hr : (r : ZMod (4*n)) = x := ZMod.natCast_zmod_val _
  have hc : Nat.Coprime r (4*n) := (ZMod.isUnit_iff_coprime _ _).mp
    (by rw [hr]; exact x.isUnit)
  rw [← hr, changeLevel_nat _ _ hc, character_nat, character_nat]
  unfold symbol
  split
  · rfl
  · have hs : (s : ℤ).gcd (r : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (hc.coprime_dvd_right ⟨4*s*m, by rw [← he]; ring⟩).symm
    rw [← he, Nat.cast_mul, Nat.cast_pow, neg_mul_eq_mul_neg, jacobiSym.mul_left,
      jacobiSym.sq_one' hs, one_mul]

end ChowlaCharacter
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8146a662632a1ef9bf08f170cb3c53294bc9a278/proofs/Erdos940.erdos_940.variants.three_powerful.R1.H2.R1.H1.lean (via LTS Wiki)
section ModClassNumber

open Finset BigOperators Filter Topology Matrix

namespace E940.ClassNumber

/-!
### Part 1: Positive Definite Binary Quadratic Forms of Discriminant `-d` and Gauss Reduction
-/

/-- Positive definite binary quadratic form `a x² + b x y + c y²` of discriminant `-d`. -/
structure BQF (d : ℕ) where
  a : ℤ
  b : ℤ
  c : ℤ
  ha : 0 < a
  hc : 0 < c
  hdisc : 4 * a * c - b ^ 2 = (d : ℤ)

namespace BQF

lemma ext {d : ℕ} {f g : BQF d} (ha : f.a = g.a) (hb : f.b = g.b) (hc : f.c = g.c) : f = g := by
  cases f; cases g; dsimp at ha hb hc; subst ha hb hc; rfl

instance (d : ℕ) : DecidableEq (BQF d) := fun f g =>
  if h : f.a = g.a ∧ f.b = g.b ∧ f.c = g.c then
    isTrue (BQF.ext h.1 h.2.1 h.2.2)
  else
    isFalse fun heq => h ⟨congrArg BQF.a heq, congrArg BQF.b heq, congrArg BQF.c heq⟩

def eval {d : ℕ} (f : BQF d) (x y : ℤ) : ℤ :=
  f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

def conj {d : ℕ} (f : BQF d) : BQF d :=
  ⟨f.a, -f.b, f.c, f.ha, f.hc, by linear_combination f.hdisc⟩

lemma eval_nonneg {d : ℕ} (f : BQF d) (x y : ℤ) : 0 ≤ f.eval x y := by
  have h4 : 4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 + (d : ℤ) * y ^ 2 := by
    dsimp only [eval]; linear_combination y ^ 2 * f.hdisc
  have hd : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
  nlinarith [f.ha, sq_nonneg (2 * f.a * x + f.b * y), sq_nonneg y]

lemma eval_pos {d : ℕ} (hd : 0 < d) (f : BQF d) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < f.eval x y := by
  have h4 : 4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 + (d : ℤ) * y ^ 2 := by
    dsimp only [eval]; linear_combination y ^ 2 * f.hdisc
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
    have hx2 : 0 < x ^ 2 := by rcases lt_or_gt_of_ne hx with h | h <;> nlinarith
    have hax : 0 < (2 * f.a * x) ^ 2 := by
      have : 2 * f.a * x ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) f.ha.ne') hx
      rcases lt_or_gt_of_ne this with h | h <;> nlinarith
    nlinarith [f.ha]
  · have hy2 : 0 < y ^ 2 := by rcases lt_or_gt_of_ne hy with h | h <;> nlinarith
    nlinarith [f.ha, sq_nonneg (2 * f.a * x + f.b * y)]

def isReduced {d : ℕ} (f : BQF d) : Prop :=
  |f.b| ≤ f.a ∧ f.a ≤ f.c

lemma isReduced_conj {d : ℕ} {f : BQF d} (hf : f.isReduced) : f.conj.isReduced := by
  simpa [isReduced, conj] using hf

/-- Elementary `T_k` action `(a, b, c) ↦ (a, b + 2ka, ak² + bk + c)` corresponding to `[[1, k], [0, 1]]`. -/
def shift {d : ℕ} (f : BQF d) (k : ℤ) (hd : 0 < d) : BQF d :=
  ⟨f.a, f.b + 2 * k * f.a, f.a * k ^ 2 + f.b * k + f.c, f.ha,
    by have := eval_pos hd f (x := k) (y := 1) (Or.inr one_ne_zero); dsimp only [eval] at this; linarith,
    by linear_combination f.hdisc⟩

/-- Elementary `S` action `(a, b, c) ↦ (c, -b, a)` corresponding to `[[0, -1], [1, 0]]`. -/
def swap {d : ℕ} (f : BQF d) : BQF d :=
  ⟨f.c, -f.b, f.a, f.hc, f.ha, by linear_combination f.hdisc⟩

/-- Proper `SL₂(ℤ)` equivalence of binary quadratic forms. -/
def SL2Equiv {d : ℕ} (f g : BQF d) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∧
    ∀ x y : ℤ, f.eval (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) = g.eval x y

/-- General `GL₂(ℤ)` equivalence of binary quadratic forms. -/
lemma SL2Equiv.refl {d : ℕ} (f : BQF d) : SL2Equiv f f :=
  ⟨1, Matrix.det_one, fun x y => by simp⟩

lemma SL2Equiv.trans {d : ℕ} {f g h : BQF d} (h1 : SL2Equiv f g) (h2 : SL2Equiv g h) :
    SL2Equiv f h := by
  obtain ⟨M₁, hd₁, he₁⟩ := h1
  obtain ⟨M₂, hd₂, he₂⟩ := h2
  refine ⟨M₁ * M₂, by rw [Matrix.det_mul, hd₁, hd₂, mul_one], fun x y => ?_⟩
  have hlin : f.eval ((M₁ * M₂) 0 0 * x + (M₁ * M₂) 0 1 * y) ((M₁ * M₂) 1 0 * x + (M₁ * M₂) 1 1 * y) =
      f.eval (M₁ 0 0 * (M₂ 0 0 * x + M₂ 0 1 * y) + M₁ 0 1 * (M₂ 1 0 * x + M₂ 1 1 * y))
        (M₁ 1 0 * (M₂ 0 0 * x + M₂ 0 1 * y) + M₁ 1 1 * (M₂ 1 0 * x + M₂ 1 1 * y)) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; congr 1 <;> ring
  rw [hlin, he₁, he₂]

lemma sl2Equiv_shift {d : ℕ} (f : BQF d) (k : ℤ) (hd : 0 < d) :
    SL2Equiv f (f.shift k hd) := by
  refine ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two], fun x y => ?_⟩
  simp [eval, shift]; ring

lemma sl2Equiv_swap {d : ℕ} (f : BQF d) : SL2Equiv f f.swap := by
  refine ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two], fun x y => ?_⟩
  simp [eval, swap]; ring

/-- Inductive relation of Gauss reduction steps (`shift` and `swap`). -/
inductive StepEquiv {d : ℕ} (hd : 0 < d) : BQF d → BQF d → Prop
  | refl (f : BQF d) : StepEquiv hd f f
  | shift (f g : BQF d) (k : ℤ) : StepEquiv hd (f.shift k hd) g → StepEquiv hd f g
  | swap (f g : BQF d) : StepEquiv hd f.swap g → StepEquiv hd f g

lemma StepEquiv.toSL2 {d : ℕ} {hd : 0 < d} {f g : BQF d} (h : StepEquiv hd f g) :
    SL2Equiv f g := by
  induction h with
  | refl f => exact SL2Equiv.refl f
  | shift f g k _ ih => exact (sl2Equiv_shift f k hd).trans ih
  | swap f g _ ih => exact (sl2Equiv_swap f).trans ih

/-- Gauss reduction: every `f : BQF d` reduces via `shift` and `swap` steps to a reduced form. -/
theorem exists_reduced_stepEquiv {d : ℕ} (hd : 0 < d) (f : BQF d) :
    ∃ g : BQF d, g.isReduced ∧ StepEquiv hd f g := by
  suffices h : ∀ n : ℕ, ∀ f : BQF d, f.a.toNat ≤ n → ∃ g : BQF d, g.isReduced ∧ StepEquiv hd f g from
    h f.a.toNat f le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hfn
    -- Choose k such that |f.b + 2*k*f.a| ≤ f.a
    set m := f.a
    have hm : 0 < m := f.ha
    set k := (-(f.b) + m) / (2 * m)
    have hdiv : (2 * m) * k + (-(f.b) + m) % (2 * m) = -(f.b) + m :=
      Int.mul_ediv_add_emod (-(f.b) + m) (2 * m)
    have hrem_nn : 0 ≤ (-(f.b) + m) % (2 * m) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (-(f.b) + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos _ (by omega)
    set f₁ := f.shift k hd
    have hb1 : |f₁.b| ≤ f₁.a := by
      dsimp only [f₁, shift]
      rw [abs_le]
      constructor <;> nlinarith
    by_cases hac : f₁.a ≤ f₁.c
    · exact ⟨f₁, ⟨hb1, hac⟩, StepEquiv.shift f f₁ k (StepEquiv.refl f₁)⟩
    · have hlt : f₁.swap.a.toNat < n := by
        dsimp only [swap, f₁, shift] at hac ⊢
        omega
      obtain ⟨g, hgr, hstep⟩ := ih f₁.swap.a.toNat hlt f₁.swap le_rfl
      exact ⟨g, hgr, StepEquiv.shift f g k (StepEquiv.swap f₁ g hstep)⟩

/-- Finset of all reduced forms of discriminant `-d`. -/
noncomputable def reducedForms (d : ℕ) : Finset (BQF d) :=
  let boxA := Finset.Icc (1 : ℤ) (d : ℤ)
  let boxB := Finset.Icc (-(d : ℤ)) (d : ℤ)
  let boxC := Finset.Icc (1 : ℤ) (d : ℤ)
  let S : Finset (ℤ × ℤ × ℤ) := (boxA ×ˢ (boxB ×ˢ boxC)).filter fun t =>
    4 * t.1 * t.2.2 - t.2.1 ^ 2 = (d : ℤ) ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2
  S.attach.image fun (t : {p // p ∈ S}) =>
    let h1 := (Finset.mem_product.mp (Finset.mem_filter.mp t.2).1)
    let h2 := (Finset.mem_product.mp h1.2)
    let ha : 0 < t.1.1 := by have := (Finset.mem_Icc.mp h1.1).1; omega
    let hc : 0 < t.1.2.2 := by have := (Finset.mem_Icc.mp h2.2).1; omega
    ⟨t.1.1, t.1.2.1, t.1.2.2, ha, hc, (Finset.mem_filter.mp t.2).2.1⟩

lemma mem_reducedForms_iff {d : ℕ} (hd : 0 < d) (f : BQF d) :
    f ∈ reducedForms d ↔ f.isReduced := by
  constructor
  · intro hf
    simp only [reducedForms, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hf
    obtain ⟨t, ht, heq⟩ := hf
    have hfilt := (Finset.mem_filter.mp ht).2
    have ha := congrArg BQF.a heq
    have hb := congrArg BQF.b heq
    have hc := congrArg BQF.c heq
    dsimp only at ha hb hc
    dsimp only [isReduced]
    rw [← ha, ← hb, ← hc]; exact ⟨hfilt.2.1, hfilt.2.2⟩
  · intro ⟨hba, hac⟩
    have ha_le : f.a ≤ (d : ℤ) := by
      have hb2 : f.b ^ 2 ≤ f.a ^ 2 := by nlinarith [(abs_le.mp hba).1, (abs_le.mp hba).2]
      have h3a2 : 3 * f.a ^ 2 ≤ (d : ℤ) := by nlinarith [f.hdisc, f.ha]
      nlinarith [f.ha]
    have hb_le : -(d : ℤ) ≤ f.b ∧ f.b ≤ (d : ℤ) := by
      have := abs_le.mp hba; constructor <;> linarith
    have hc_le : f.c ≤ (d : ℤ) := by
      have hb2 : f.b ^ 2 ≤ f.a * f.c := by nlinarith [(abs_le.mp hba).1, (abs_le.mp hba).2, f.ha]
      have h3c : 3 * f.a * f.c ≤ (d : ℤ) := by linarith [f.hdisc]
      nlinarith [f.ha, f.hc]
    simp only [reducedForms, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨(f.a, (f.b, f.c)), ?_, BQF.ext rfl rfl rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith [f.ha], ha_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb_le, Finset.mem_Icc.mpr ⟨by linarith [f.hc], hc_le⟩⟩⟩,
      f.hdisc, hba, hac⟩

/-- Uniqueness of reduced forms under `GL₂(ℤ)` equivalence: if `f, g` are reduced and `GL2Equiv f g`,
then `g = f ∨ g = f.conj`. -/
noncomputable def repForm {d : ℕ} (f : BQF d) (n : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := 2 * (n : ℤ) + 1
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun p => f.eval p.1 p.2 = (n : ℤ)

lemma mem_repForm_iff {d : ℕ} (hd : 0 < d) {f : BQF d} (hf : f.isReduced) (n : ℕ) (p : ℤ × ℤ) :
    p ∈ repForm f n ↔ f.eval p.1 p.2 = (n : ℤ) := by
  simp only [repForm, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have h4 : 4 * f.a * (n : ℤ) = (2 * f.a * p.1 + f.b * p.2) ^ 2 + (d : ℤ) * p.2 ^ 2 := by
    rw [← h]; dsimp only [eval]; linear_combination p.2 ^ 2 * f.hdisc
  have hy_sq : p.2 ^ 2 ≤ 4 * f.a * (n : ℤ) := by
    have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    nlinarith [sq_nonneg (2 * f.a * p.1 + f.b * p.2), sq_nonneg p.2]
  have hy_sq2 : 3 * p.2 ^ 2 ≤ 4 * (n : ℤ) := by
    have hb2 : f.b ^ 2 ≤ f.a ^ 2 := by nlinarith [(abs_le.mp hf.1).1, (abs_le.mp hf.1).2]
    have h3 : 3 * f.a ^ 2 ≤ (d : ℤ) := by nlinarith [f.hdisc, hf.2, f.ha]
    have h3a : 3 * f.a * p.2 ^ 2 ≤ (d : ℤ) * p.2 ^ 2 := by
      have : 3 * f.a ≤ (d : ℤ) := by nlinarith [f.ha]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg p.2)
    -- Better: 4*a*n = (2ax+by)^2 + d*y^2 ≥ 3*a^2*y^2 -> 4*n ≥ 3*a*y^2 ≥ 3*y^2!
    have h3a2y : 3 * f.a ^ 2 * p.2 ^ 2 ≤ 4 * f.a * (n : ℤ) := by
      nlinarith [sq_nonneg (2 * f.a * p.1 + f.b * p.2), sq_nonneg p.2]
    nlinarith [f.ha, sq_nonneg p.2]
  have hy_le : |p.2| ≤ 2 * (n : ℤ) + 1 := by
    have h1 : p.2 ^ 2 ≤ (2 * (n : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg p.2]
    rw [abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  have hx_le : |p.1| ≤ 2 * (n : ℤ) + 1 := by
    have h2ax : (2 * f.a * p.1 + f.b * p.2) ^ 2 ≤ 4 * f.a * (n : ℤ) := by
      have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
      nlinarith [sq_nonneg p.2]
    have h2ax_abs : |2 * f.a * p.1 + f.b * p.2| ≤ 2 * f.a * (n : ℤ) + 2 * f.a := by
      have : (2 * f.a * p.1 + f.b * p.2) ^ 2 ≤ (2 * f.a * (n : ℤ) + 2 * f.a) ^ 2 := by
        nlinarith [f.ha, sq_nonneg (n : ℤ)]
      rw [abs_le]; exact ⟨by nlinarith [f.ha], by nlinarith [f.ha]⟩
    have hby_abs : |f.b * p.2| ≤ f.a * (2 * (n : ℤ) + 1) := by
      rw [abs_mul]; exact mul_le_mul hf.1 hy_le (abs_nonneg p.2) f.ha.le
    have h2a_p1 : |2 * f.a * p.1| ≤ |2 * f.a * p.1 + f.b * p.2| + |f.b * p.2| := by
      have := abs_sub (2 * f.a * p.1 + f.b * p.2) (f.b * p.2)
      simpa using this
    have h2a_bound : 2 * f.a * |p.1| ≤ 2 * f.a * (2 * (n : ℤ) + 1) + f.a := by
      have heq : |2 * f.a * p.1| = 2 * f.a * |p.1| := by
        rw [abs_mul, abs_of_pos (by linarith [f.ha])]
      rw [← heq]; linarith
    have h2a_strict : 2 * f.a * |p.1| < 2 * f.a * (2 * (n : ℤ) + 2) := by linarith [f.ha]
    have hp1_lt : |p.1| < 2 * (n : ℤ) + 2 := by nlinarith [f.ha]
    omega
  exact ⟨abs_le.mp hx_le, abs_le.mp hy_le⟩

/-- Number of roots of `b² + d ≡ 0 (mod 4n)` with `0 ≤ b < 2n`. -/
def rootCount (d n : ℕ) : ℕ :=
  ((Finset.range (2 * n)).filter fun b => 4 * n ∣ b ^ 2 + d).card


/-- Every root `b ∈ [0, 2n)` of `4n ∣ b² + d` injects into primitive representations of `n` by reduced forms,
hence `∑_{m² ∣ n} rootCount d (n / m²) ≤ ∑_{g ∈ reducedForms d} (repForm g n).card`. -/
lemma sum_sq_div_rootCount_le_repForm {d : ℕ} (hd : 0 < d) (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), rootCount d (n / m ^ 2)) ≤
      ∑ g ∈ reducedForms d, (repForm g n).card := by
  classical
  -- Step 1: For any n' ≥ 1, rootCount d n' ≤ ∑ g ∈ reducedForms d, #(primitive reps of n' by g)
  have hprim : ∀ n' : ℕ, 1 ≤ n' →
      rootCount d n' ≤ ∑ g ∈ reducedForms d,
        ((repForm g n').filter fun p => Int.gcd p.1 p.2 = 1).card := by
    intro n' hn'
    let roots := (Finset.range (2 * n')).filter fun b => 4 * n' ∣ b ^ 2 + d
    -- For each b ∈ roots, form f_b = ⟨n', b, (b² + d)/(4n')⟩ and reduce to g_b ∈ reducedForms d via M_b ∈ SL₂(ℤ)
    have hred : ∀ b (hb : b ∈ roots), ∃ (g : BQF d) (M : Matrix (Fin 2) (Fin 2) ℤ),
        g ∈ reducedForms d ∧ M.det = 1 ∧
        ∀ x y : ℤ, (⟨(n' : ℤ), (b : ℤ), (((b ^ 2 + d) / (4 * n') : ℕ) : ℤ),
          by exact_mod_cast hn',
          by
            have h4n := (Finset.mem_filter.mp hb).2
            have hpos : 0 < (b ^ 2 + d) / (4 * n') := Nat.div_pos (Nat.le_of_dvd (by omega) h4n) (by omega)
            exact_mod_cast hpos,
          by
            have h4n := (Finset.mem_filter.mp hb).2
            have hmul : 4 * n' * ((b ^ 2 + d) / (4 * n')) = b ^ 2 + d := Nat.mul_div_cancel' h4n
            have hZ : (4 * (n' : ℤ)) * (((b ^ 2 + d) / (4 * n') : ℕ) : ℤ) = (b : ℤ) ^ 2 + (d : ℤ) := by
              exact_mod_cast hmul
            linarith⟩ : BQF d).eval (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) = g.eval x y := by
      intro b hb
      have h4n := (Finset.mem_filter.mp hb).2
      let fb : BQF d := ⟨(n' : ℤ), (b : ℤ), (((b ^ 2 + d) / (4 * n') : ℕ) : ℤ),
        by exact_mod_cast hn',
        by
          have hpos : 0 < (b ^ 2 + d) / (4 * n') := Nat.div_pos (Nat.le_of_dvd (by omega) h4n) (by omega)
          exact_mod_cast hpos,
        by
          have hmul : 4 * n' * ((b ^ 2 + d) / (4 * n')) = b ^ 2 + d := Nat.mul_div_cancel' h4n
          have hZ : (4 * (n' : ℤ)) * (((b ^ 2 + d) / (4 * n') : ℕ) : ℤ) = (b : ℤ) ^ 2 + (d : ℤ) := by
            exact_mod_cast hmul
          linarith⟩
      obtain ⟨g, hgr, hstep⟩ := exists_reduced_stepEquiv hd fb
      obtain ⟨M, hMdet, hMe⟩ := hstep.toSL2
      exact ⟨g, M, (mem_reducedForms_iff hd g).mpr hgr, hMdet, hMe⟩
    choose g_b M_b hg_mem hM_det hM_eq using hred
    -- Map b ∈ roots to ⟨g_b b, (M_b⁻¹) * (1, 0)⟩ = ⟨g_b b, (M 1 1, -M 1 0)⟩
    let Φ : (b : {x // x ∈ roots}) → (g : BQF d) × (ℤ × ℤ) := fun b =>
      ⟨g_b b.1 b.2, (M_b b.1 b.2 1 1, -(M_b b.1 b.2 1 0))⟩
    let Target := (reducedForms d).sigma fun g => (repForm g n').filter fun p => Int.gcd p.1 p.2 = 1
    have hTarget_card : Target.card = ∑ g ∈ reducedForms d, ((repForm g n').filter fun p => Int.gcd p.1 p.2 = 1).card :=
      Finset.card_sigma _ _
    rw [← hTarget_card, rootCount]
    calc roots.card = roots.attach.card := (Finset.card_attach).symm
      _ ≤ Target.card := by
        refine Finset.card_le_card_of_injOn Φ ?_ ?_
        · intro b _
          rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter]
          refine ⟨hg_mem b.1 b.2, ?_, ?_⟩
          · rw [mem_repForm_iff hd ((mem_reducedForms_iff hd _).mp (hg_mem b.1 b.2))]
            have h1 := hM_eq b.1 b.2 (M_b b.1 b.2 1 1) (-(M_b b.1 b.2 1 0))
            have hdet := hM_det b.1 b.2
            rw [Matrix.det_fin_two] at hdet
            have hx : M_b b.1 b.2 0 0 * M_b b.1 b.2 1 1 + M_b b.1 b.2 0 1 * -(M_b b.1 b.2 1 0) = 1 := by linarith
            have hy : M_b b.1 b.2 1 0 * M_b b.1 b.2 1 1 + M_b b.1 b.2 1 1 * -(M_b b.1 b.2 1 0) = 0 := by ring
            rw [hx, hy] at h1
            simp only [eval, mul_one, mul_zero, add_zero, one_pow, zero_pow two_ne_zero] at h1
            exact h1.symm
          · have hdet := hM_det b.1 b.2
            rw [Matrix.det_fin_two] at hdet
            have hcop : IsCoprime (M_b b.1 b.2 1 1) (-(M_b b.1 b.2 1 0)) :=
              ⟨M_b b.1 b.2 0 0, M_b b.1 b.2 0 1, by linarith⟩
            exact Int.isCoprime_iff_gcd_eq_one.mp hcop
        · intro b₁ _ b₂ _ heq
          dsimp only [Φ] at heq
          have hg_eq : g_b b₁.1 b₁.2 = g_b b₂.1 b₂.2 := congrArg Sigma.fst heq
          have hp_eq : (M_b b₁.1 b₁.2 1 1, -(M_b b₁.1 b₁.2 1 0)) = (M_b b₂.1 b₂.2 1 1, -(M_b b₂.1 b₂.2 1 0)) :=
            congrArg Sigma.snd heq
          have h11 : M_b b₁.1 b₁.2 1 1 = M_b b₂.1 b₂.2 1 1 := congrArg Prod.fst hp_eq
          have h10 : M_b b₁.1 b₁.2 1 0 = M_b b₂.1 b₂.2 1 0 := by
            have := congrArg Prod.snd hp_eq; dsimp only at this; omega
          -- Compute K = M₁ * M₂⁻¹: row 1 of K is (0, 1) and det K = 1, so K = [[1, k], [0, 1]]!
          set M₁ := M_b b₁.1 b₁.2
          set M₂ := M_b b₂.1 b₂.2
          have hd₁ := hM_det b₁.1 b₁.2
          have hd₂ := hM_det b₂.1 b₂.2
          rw [Matrix.det_fin_two] at hd₁ hd₂
          set k : ℤ := -(M₁ 0 0 * M₂ 0 1) + M₁ 0 1 * M₂ 0 0
          -- For all u, v: fb₁(u + k*v, v) = fb₂(u, v) via (x, y) = M₂⁻¹ (u, v)
          have hfb_eq : ∀ u v : ℤ,
              ((n' : ℤ) * (u + k * v) ^ 2 + (b₁.1 : ℤ) * (u + k * v) * v + (((b₁.1 ^ 2 + d) / (4 * n') : ℕ) : ℤ) * v ^ 2) =
              ((n' : ℤ) * u ^ 2 + (b₂.1 : ℤ) * u * v + (((b₂.1 ^ 2 + d) / (4 * n') : ℕ) : ℤ) * v ^ 2) := by
            intro u v
            set x : ℤ := M₂ 1 1 * u - M₂ 0 1 * v
            set y : ℤ := -(M₂ 1 0) * u + M₂ 0 0 * v
            have h1 := hM_eq b₁.1 b₁.2 x y
            have h2 := hM_eq b₂.1 b₂.2 x y
            rw [hg_eq] at h1
            have h12 : _ = _ := h1.trans h2.symm
            have hx2 : M₂ 0 0 * x + M₂ 0 1 * y = u := by dsimp only [x, y]; linear_combination u * hd₂
            have hy2 : M₂ 1 0 * x + M₂ 1 1 * y = v := by dsimp only [x, y]; linear_combination v * hd₂
            have hx1 : M₁ 0 0 * x + M₁ 0 1 * y = u + k * v := by
              dsimp only [x, y, k]; rw [← h11, ← h10]; linear_combination u * hd₁
            have hy1 : M₁ 1 0 * x + M₁ 1 1 * y = v := by
              dsimp only [x, y]; rw [h10, h11]; linear_combination v * hd₂
            dsimp only [eval] at h12
            rw [hx1, hy1, hx2, hy2] at h12
            exact h12
          -- Compare coefficient of u*v using (u, v) = (1, 1) and (-1, 1)
          have h11' := hfb_eq 1 1
          have hm11' := hfb_eq (-1) 1
          have hb_diff : (b₂.1 : ℤ) = (b₁.1 : ℤ) + 2 * (n' : ℤ) * k := by linarith
          have hr₁ := Finset.mem_range.mp (Finset.mem_filter.mp b₁.2).1
          have hr₂ := Finset.mem_range.mp (Finset.mem_filter.mp b₂.2).1
          have hk0 : k = 0 := by nlinarith
          have hb_eq : b₁.1 = b₂.1 := by
            rw [hk0] at hb_diff; omega
          exact Subtype.ext hb_eq
  -- Step 2: Sum over square divisors m² ∣ n; scaling primitive reps of n/m² by m gives disjoint reps of n!
  have hdisj_sum : ∀ g ∈ reducedForms d,
      ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n),
        ((repForm g (n / m ^ 2)).filter fun p => Int.gcd p.1 p.2 = 1).card ≤ (repForm g n).card := by
    intro g hg
    let Dom := (n.divisors.filter fun m => m ^ 2 ∣ n).sigma fun m =>
      (repForm g (n / m ^ 2)).filter fun p => Int.gcd p.1 p.2 = 1
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun t => ((t.1 : ℤ) * t.2.1, (t.1 : ℤ) * t.2.2)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at ht
      obtain ⟨⟨hmd, hm2⟩, hrep, _⟩ := ht
      rw [Finset.mem_coe, mem_repForm_iff hd ((mem_reducedForms_iff hd g).mp hg)]
      have hev := (mem_repForm_iff hd ((mem_reducedForms_iff hd g).mp hg) _ _).mp hrep
      have hmul : (t.1 : ℤ) ^ 2 * ((n / t.1 ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hm2
      dsimp only [eval] at hev ⊢
      linear_combination (t.1 : ℤ) ^ 2 * hev + hmul
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at ht₁ ht₂
      have hm1pos : 0 < t₁.1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ht₁.1.1).1 (by omega)
      have hm2pos : 0 < t₂.1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ht₂.1.1).1 (by omega)
      have hx : (t₁.1 : ℤ) * t₁.2.1 = (t₂.1 : ℤ) * t₂.2.1 := congrArg Prod.fst heq
      have hy : (t₁.1 : ℤ) * t₁.2.2 = (t₂.1 : ℤ) * t₂.2.2 := congrArg Prod.snd heq
      have hgcd1 : Int.gcd ((t₁.1 : ℤ) * t₁.2.1) ((t₁.1 : ℤ) * t₁.2.2) = t₁.1 := by
        rw [Int.gcd_mul_left, ht₁.2.2, mul_one]; exact Int.natAbs_natCast t₁.1
      have hgcd2 : Int.gcd ((t₂.1 : ℤ) * t₂.2.1) ((t₂.1 : ℤ) * t₂.2.2) = t₂.1 := by
        rw [Int.gcd_mul_left, ht₂.2.2, mul_one]; exact Int.natAbs_natCast t₂.1
      have hm_eq : t₁.1 = t₂.1 := by rw [← hgcd1, hx, hy, hgcd2]
      rcases t₁ with ⟨m₁, x₁, y₁⟩; rcases t₂ with ⟨m₂, x₂, y₂⟩
      dsimp only at hm_eq hx hy hm1pos; subst hm_eq
      have hmne : (m₁ : ℤ) ≠ 0 := by exact_mod_cast hm1pos.ne'
      have hx' : x₁ = x₂ := mul_left_cancel₀ hmne hx
      have hy' : y₁ = y₂ := mul_left_cancel₀ hmne hy
      subst hx' hy'; rfl
  calc ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), rootCount d (n / m ^ 2)
      ≤ ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n),
          ∑ g ∈ reducedForms d, ((repForm g (n / m ^ 2)).filter fun p => Int.gcd p.1 p.2 = 1).card := by
        refine Finset.sum_le_sum fun m hm => hprim (n / m ^ 2) ?_
        have ⟨hmd, hm2⟩ := Finset.mem_filter.mp hm
        have hmpos : 0 < m ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hmd).1 (by omega)) 2
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hm2) hmpos
    _ = ∑ g ∈ reducedForms d, ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n),
          ((repForm g (n / m ^ 2)).filter fun p => Int.gcd p.1 p.2 = 1).card := Finset.sum_comm
    _ ≤ ∑ g ∈ reducedForms d, (repForm g n).card := Finset.sum_le_sum hdisj_sum

/-- Elementary upper bound on lattice points in an ellipse `a x² + b x y + c y² ≤ X`. -/
lemma sum_repForm_le_ellipse {d : ℕ} (hd : 0 < d) {f : BQF d} (hf : f.isReduced) (X : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, ((repForm f n).card : ℝ)) ≤
      (8 / Real.sqrt (d : ℝ)) * (X : ℝ) +
      (2 * Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (f.a : ℝ)) * Real.sqrt (X : ℝ) + 1 := by
  have hfa_pos : (0 : ℝ) < (f.a : ℝ) := by exact_mod_cast f.ha
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  set Y : ℕ := Nat.floor (Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)))
  set S_y : Finset ℤ := Finset.Icc (-(Y : ℤ)) (Y : ℤ)
  -- For each y ∈ S_y, x lies in an interval of length ≤ 2 * √(X / a)
  let xLo (y : ℤ) : ℤ := Int.ceil ((-(f.b : ℝ) * (y : ℝ) - Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)))
  let xHi (y : ℤ) : ℤ := Int.floor ((-(f.b : ℝ) * (y : ℝ) + Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)))
  let Box : Finset (ℤ × ℤ) := S_y.biUnion fun y => (Finset.Icc (xLo y) (xHi y)).image fun x => (x, y)
  have hcard_le : (∑ n ∈ Finset.Icc 1 X, (repForm f n).card) ≤ Box.card := by
    let All := (Finset.Icc 1 X).biUnion fun n => repForm f n
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 X : Set ℕ) (fun n => repForm f n) := by
      intro n₁ _ n₂ _ hne
      change Disjoint (repForm f n₁) (repForm f n₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 := (mem_repForm_iff hd hf n₁ p).mp hp₁
      have h2 := (mem_repForm_iff hd hf n₂ p).mp hp₂
      exact hne (by exact_mod_cast h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun p hp => ?_
    rw [Finset.mem_biUnion] at hp
    obtain ⟨n, hn, hp_rep⟩ := hp
    have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
    have hev : f.eval p.1 p.2 = (n : ℤ) := (mem_repForm_iff hd hf n p).mp hp_rep
    have h4R : (2 * (f.a : ℝ) * (p.1 : ℝ) + (f.b : ℝ) * (p.2 : ℝ)) ^ 2 + (d : ℝ) * (p.2 : ℝ) ^ 2 ≤
        4 * (f.a : ℝ) * (X : ℝ) := by
      have h4Z : (2 * f.a * p.1 + f.b * p.2) ^ 2 + (d : ℤ) * p.2 ^ 2 = 4 * f.a * (n : ℤ) := by
        rw [← hev]; dsimp only [eval]; linear_combination -(p.2 ^ 2 * f.hdisc)
      have h4R' : (2 * (f.a : ℝ) * (p.1 : ℝ) + (f.b : ℝ) * (p.2 : ℝ)) ^ 2 + (d : ℝ) * (p.2 : ℝ) ^ 2 =
          4 * (f.a : ℝ) * (n : ℝ) := by exact_mod_cast h4Z
      have hnXR : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
      nlinarith
    have hy_mem : p.2 ∈ S_y := by
      have hysq : (p.2 : ℝ) ^ 2 ≤ 4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]; nlinarith [sq_nonneg (2 * (f.a : ℝ) * (p.1 : ℝ) + (f.b : ℝ) * (p.2 : ℝ))]
      have hyabs : |(p.2 : ℝ)| ≤ Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hysq
      have hyNat : p.2.natAbs ≤ Y := by
        refine Nat.le_floor ?_
        have : (p.2.natAbs : ℝ) = |(p.2 : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rwa [this]
      rw [Finset.mem_Icc]; omega
    have hx_mem : p.1 ∈ Finset.Icc (xLo p.2) (xHi p.2) := by
      have hsq : (2 * (f.a : ℝ) * (p.1 : ℝ) + (f.b : ℝ) * (p.2 : ℝ)) ^ 2 ≤ 4 * (f.a : ℝ) * (X : ℝ) := by
        nlinarith [sq_nonneg (p.2 : ℝ)]
      have habs : |2 * (f.a : ℝ) * (p.1 : ℝ) + (f.b : ℝ) * (p.2 : ℝ)| ≤ Real.sqrt (4 * (f.a : ℝ) * (X : ℝ)) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      have ⟨hl, hu⟩ := abs_le.mp habs
      rw [Finset.mem_Icc]
      refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
      · rw [div_le_iff₀ (by positivity)]; linarith
      · rw [le_div_iff₀ (by positivity)]; linarith
    rw [Finset.mem_biUnion]
    exact ⟨p.2, hy_mem, Finset.mem_image.mpr ⟨p.1, hx_mem, by cases p; rfl⟩⟩
  have hBox_card : (Box.card : ℝ) ≤
      (2 * Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) + 1) *
      (2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1) := by
    have hstep1 : Box.card ≤ ∑ y ∈ S_y, (Finset.Icc (xLo y) (xHi y)).card := by
      calc Box.card ≤ ∑ y ∈ S_y, ((Finset.Icc (xLo y) (xHi y)).image fun x => (x, y)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ y ∈ S_y, (Finset.Icc (xLo y) (xHi y)).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hrow : ∀ y : ℤ, ((Finset.Icc (xLo y) (xHi y)).card : ℝ) ≤ 2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1 := by
      intro y
      by_cases hle : xLo y ≤ xHi y
      · have hcard : ((Finset.Icc (xLo y) (xHi y)).card : ℝ) = (xHi y : ℝ) - (xLo y : ℝ) + 1 := by
          rw [Int.card_Icc]; have : 0 ≤ xHi y + 1 - xLo y := by omega
          have h1 : ((xHi y + 1 - xLo y).toNat : ℤ) = xHi y + 1 - xLo y := Int.toNat_of_nonneg this
          have h2 : (((xHi y + 1 - xLo y).toNat : ℕ) : ℝ) = (xHi y : ℝ) + 1 - (xLo y : ℝ) := by
            exact_mod_cast h1
          linarith
        rw [hcard]
        have hlo : (-(f.b : ℝ) * (y : ℝ) - Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)) ≤ (xLo y : ℝ) :=
          Int.le_ceil _
        have hhi : (xHi y : ℝ) ≤ (-(f.b : ℝ) * (y : ℝ) + Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)) :=
          Int.floor_le _
        have hdiff : (xHi y : ℝ) - (xLo y : ℝ) ≤ Real.sqrt (4 * (f.a : ℝ) * (X : ℝ)) / (f.a : ℝ) := by
          have : (-(f.b : ℝ) * (y : ℝ) + Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)) -
              (-(f.b : ℝ) * (y : ℝ) - Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)) =
              Real.sqrt (4 * (f.a : ℝ) * (X : ℝ)) / (f.a : ℝ) := by field_simp; ring
          linarith
        have hsq : Real.sqrt (4 * (f.a : ℝ) * (X : ℝ)) / (f.a : ℝ) = 2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) := by
          have h1 : Real.sqrt (4 * (f.a : ℝ) * (X : ℝ)) = 2 * Real.sqrt (f.a : ℝ) * Real.sqrt (X : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
          rw [h1, Real.sqrt_div hX_pos.le]
          have hsqa : Real.sqrt (f.a : ℝ) * Real.sqrt (f.a : ℝ) = (f.a : ℝ) := Real.mul_self_sqrt hfa_pos.le
          have hsqapos : 0 < Real.sqrt (f.a : ℝ) := Real.sqrt_pos.mpr hfa_pos
          rw [← hsqa]; field_simp; rw [Real.sq_sqrt (sq_nonneg _)]
        linarith
      · have hemp : Finset.Icc (xLo y) (xHi y) = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    have hSy_card : (S_y.card : ℝ) ≤ 2 * Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) + 1 := by
      have hc : S_y.card = 2 * Y + 1 := by
        dsimp only [S_y]; rw [Int.card_Icc]; omega
      rw [hc]; push_cast
      have hYle : (Y : ℝ) ≤ Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) := Nat.floor_le (by positivity)
      linarith
    calc (Box.card : ℝ) ≤ ∑ y ∈ S_y, ((Finset.Icc (xLo y) (xHi y)).card : ℝ) := by exact_mod_cast hstep1
      _ ≤ ∑ _y ∈ S_y, (2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1) := Finset.sum_le_sum fun y _ => hrow y
      _ = (S_y.card : ℝ) * (2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) + 1) * (2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_right hSy_card (by positivity)
  have hprod_eq : (2 * Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) + 1) *
      (2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1) =
      (8 / Real.sqrt (d : ℝ)) * (X : ℝ) +
      (2 * Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (f.a : ℝ)) * Real.sqrt (X : ℝ) + 1 := by
    have h1 : Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) =
        Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ) := by
      rw [show 4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ) = (4 * (f.a : ℝ) / (d : ℝ)) * (X : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    have h2 : Real.sqrt ((X : ℝ) / (f.a : ℝ)) = Real.sqrt (X : ℝ) / Real.sqrt (f.a : ℝ) :=
      Real.sqrt_div hX_pos.le _
    have h3 : Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) / Real.sqrt (f.a : ℝ) = 2 / Real.sqrt (d : ℝ) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      have hsqa : Real.sqrt (f.a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfa_pos).ne'
      field_simp
    have h4 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
    rw [h1, h2]
    have hcross : 2 * (Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ)) *
        (2 * (Real.sqrt (X : ℝ) / Real.sqrt (f.a : ℝ))) = (8 / Real.sqrt (d : ℝ)) * (X : ℝ) := by
      calc _ = 4 * (Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) / Real.sqrt (f.a : ℝ)) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
        _ = 4 * (2 / Real.sqrt (d : ℝ)) * (X : ℝ) := by rw [h3, h4]
        _ = (8 / Real.sqrt (d : ℝ)) * (X : ℝ) := by ring
    linarith [show (2 * (Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ)) + 1) *
        (2 * (Real.sqrt (X : ℝ) / Real.sqrt (f.a : ℝ)) + 1) =
        2 * (Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ)) * (2 * (Real.sqrt (X : ℝ) / Real.sqrt (f.a : ℝ))) +
        (2 * Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (f.a : ℝ)) * Real.sqrt (X : ℝ) + 1 by ring]
  have hcast : (∑ n ∈ Finset.Icc 1 X, ((repForm f n).card : ℝ)) ≤ (Box.card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-- Elementary Dirichlet Class Number Lower Bound:
`(√d / 8) * L(1, jacobiChar d) ≤ (reducedForms d).card` for squarefree `d ≡ 3 (mod 8)`. -/
theorem class_number_lower_bound {d q : ℕ} [NeZero q] (hd_pos : 0 < d)
    (χ : DirichletCharacter ℂ q) (hχne : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    (hprime : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ n.divisors, (χ k).re) ≤
        ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount d (n / m ^ 2) : ℝ)) :
    (Real.sqrt (d : ℝ) / 8) * (DirichletCharacter.LFunction χ 1).re ≤
      ((reducedForms d).card : ℝ) := by
  have hlim := E940.Siegel.tendsto_conv_one_char χ hχne hχ2
  -- Define C_err = ∑_{f ∈ reducedForms d} (2*√(4a/d) + 2/√a)
  let C_err : ℝ := ∑ f ∈ reducedForms d, (2 * Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (f.a : ℝ))
  let R : ℝ := ((reducedForms d).card : ℝ)
  have hupper : ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) / (X : ℝ) ≤
        (8 / Real.sqrt (d : ℝ)) * R + C_err / Real.sqrt (X : ℝ) + R / (X : ℝ) := by
    intro X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hnum : (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) ≤
        (8 / Real.sqrt (d : ℝ)) * R * (X : ℝ) + C_err * Real.sqrt (X : ℝ) + R := by
      have h1 : (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) ≤
          ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount d (n / m ^ 2) : ℝ) := by
        exact Finset.sum_le_sum fun n hn =>
          hprime n (Finset.mem_Icc.mp hn).1
      have h2 : (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount d (n / m ^ 2) : ℝ)) ≤
          ∑ f ∈ reducedForms d, ∑ n ∈ Finset.Icc 1 X, ((repForm f n).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun n hn => ?_
        exact_mod_cast sum_sq_div_rootCount_le_repForm hd_pos n (Finset.mem_Icc.mp hn).1
      have h3 : (∑ f ∈ reducedForms d, ∑ n ∈ Finset.Icc 1 X, ((repForm f n).card : ℝ)) ≤
          ∑ f ∈ reducedForms d, ((8 / Real.sqrt (d : ℝ)) * (X : ℝ) +
            (2 * Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (f.a : ℝ)) * Real.sqrt (X : ℝ) + 1) :=
        Finset.sum_le_sum fun f hf => sum_repForm_le_ellipse hd_pos ((mem_reducedForms_iff hd_pos f).mp hf) X hX
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul] at h3
      dsimp only [R, C_err]
      linarith
    have hmul_sq : C_err / Real.sqrt (X : ℝ) * (X : ℝ) = C_err * Real.sqrt (X : ℝ) := by
      have hsqpos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
      rw [div_mul_eq_mul_div, div_eq_iff hsqpos.ne', mul_assoc, Real.mul_self_sqrt hXpos.le]
    rw [div_le_iff₀ hXpos]
    calc _ ≤ (8 / Real.sqrt (d : ℝ)) * R * (X : ℝ) + C_err * Real.sqrt (X : ℝ) + R := hnum
      _ = ((8 / Real.sqrt (d : ℝ)) * R + C_err / Real.sqrt (X : ℝ) + R / (X : ℝ)) * (X : ℝ) := by
        rw [add_mul, add_mul, div_mul_cancel₀ _ hXpos.ne', hmul_sq]
  -- Pass to limit as X → ∞
  have hlim_rhs : Tendsto (fun X : ℕ => (8 / Real.sqrt (d : ℝ)) * R + C_err / Real.sqrt (X : ℝ) + R / (X : ℝ))
      atTop (𝓝 ((8 / Real.sqrt (d : ℝ)) * R + 0 + 0)) := by
    refine (tendsto_const_nhds.add ?_).add ?_
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C_err
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul R
  rw [add_zero, add_zero] at hlim_rhs
  have hle : (DirichletCharacter.LFunction χ 1).re ≤ (8 / Real.sqrt (d : ℝ)) * R :=
    le_of_tendsto_of_tendsto hlim hlim_rhs (by filter_upwards [Filter.eventually_ge_atTop 1] with X hX; exact hupper X hX)
  have hsqd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  have h1 := mul_le_mul_of_nonneg_left hle hsqd.le
  have hcancel : Real.sqrt (d : ℝ) * (8 / Real.sqrt (d : ℝ) * R) = 8 * R := by field_simp
  linarith


/-- A reduced form of discriminant `-4n` with nonzero middle coefficient
gives a positive representation, including at the reduction boundaries. -/
lemma represented_of_reduced {n : ℕ} {f : BQF (4 * n)} (hf : f.isReduced)
    (hb : f.b ≠ 0) : OMA.S_mo_501319.represented n := by
  have hdisc := f.hdisc
  push_cast at hdisc
  have hsq : 2 ∣ f.b ^ 2 := by
    refine ⟨2 * (f.a * f.c - n), ?_⟩
    linarith
  have hb2 : (2 : ℤ) ∣ f.b :=
    (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow hsq
  have heven : f.b % 2 = 0 := Int.emod_eq_zero_of_dvd hb2
  let k : ℤ := f.b / 2
  have hk : f.b = 2 * k := by dsimp [k]; omega
  obtain ⟨hab, hac⟩ := hf
  rw [hk, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at hab
  have hx : 0 < |k| := abs_pos.mpr (by omega)
  have hy : 0 < f.a - |k| := by omega
  have hz : 0 < f.c - |k| := by omega
  have hd := f.hdisc
  rw [hk, Nat.cast_mul, Nat.cast_ofNat] at hd
  refine ⟨|k|.toNat, (f.a - |k|).toNat, (f.c - |k|).toNat, by omega, by omega, by omega, ?_⟩
  zify
  rw [Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy.le, Int.toNat_of_nonneg hz.le]
  nlinarith [sq_abs k]

lemma reducedForms_card_le_divisors {n : ℕ} (hn : 0 < n)
    (hnrep : ¬ OMA.S_mo_501319.represented n) :
    (reducedForms (4 * n)).card ≤ n.divisors.card := by
  classical
  have hd : 0 < 4 * n := by omega
  have hb {f : BQF (4 * n)} (hf : f ∈ reducedForms (4 * n)) : f.b = 0 :=
    not_ne_iff.mp fun h => hnrep (represented_of_reduced ((mem_reducedForms_iff hd f).mp hf) h)
  have hprod {f : BQF (4 * n)} (hf : f ∈ reducedForms (4 * n)) : f.a.toNat * f.c.toNat = n := by
    have hh := f.hdisc
    rw [hb hf, Nat.cast_mul, Nat.cast_ofNat] at hh
    have h : f.a * f.c = n := by nlinarith
    exact_mod_cast (show (↑f.a.toNat : ℤ) * ↑f.c.toNat = ↑n by simpa [Int.toNat_of_nonneg f.ha.le, Int.toNat_of_nonneg f.hc.le] using h)
  refine Finset.card_le_card_of_injOn (fun f : BQF (4 * n) => f.a.toNat) ?_ ?_
  · intro f hf
    exact Nat.mem_divisors.mpr ⟨⟨f.c.toNat, (hprod hf).symm⟩, hn.ne'⟩
  · intro f hf g hg ha
    change f.a.toNat = g.a.toNat at ha
    have hc : f.c.toNat = g.c.toNat := by
      apply mul_left_cancel₀ (show f.a.toNat ≠ 0 by have := f.ha; omega)
      rw [hprod hf, ha, hprod hg]
    exact BQF.ext (by have := f.ha; have := g.ha; omega) ((hb hf).trans (hb hg).symm)
      (by have := f.hc; have := g.hc; omega)

end BQF
end E940.ClassNumber
end ModClassNumber

namespace E940.ClassNumber.BQF
open Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8146a662632a1ef9bf08f170cb3c53294bc9a278/proofs/Erdos940.erdos_940.variants.three_powerful.R1.H2.R1.H1.lean (via LTS Wiki)

/-- For discriminant `-4n` the middle coefficient is even, and its half
is a root of `t² + n` modulo the leading coefficient. -/
lemma rootCount_four (n r : ℕ) [NeZero r] :
    rootCount (4*n) r = (Finset.univ.filter fun t : ZMod r => t ^ 2 + (n : ZMod r) = 0).card := by
  rw [rootCount]
  refine Finset.card_bij (fun (b : ℕ) _ => ((b / 2 : ℕ) : ZMod r)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hb
    have h2dvd : 2 ∣ b^2 := by
      have h2 : 2 ∣ b^2 + 4*n := (show 2 ∣ 4*r from ⟨2*r, by ring⟩).trans hd
      exact (Nat.dvd_add_iff_left (show 2 ∣ 4*n from ⟨2*n, by ring⟩)).mpr h2
    have h2 : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow h2dvd
    have hb2 : b = 2 * (b/2) := by omega
    have he : r ∣ (b/2)^2 + n := by
      obtain ⟨q, hq⟩ := hd
      refine ⟨q, ?_⟩
      nlinarith only [hq, show b^2 = 4 * (b/2)^2 by nth_rw 1 [hb2]; ring]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ r).mpr he
  · intro a ha b hb he
    have halve {c : ℕ} (hc : c ∈ (Finset.range (2*r)).filter fun b => 4*r ∣ b^2 + 4*n) :
        c = 2 * (c / 2) ∧ c / 2 < r := by
      obtain ⟨hc, hd⟩ := Finset.mem_filter.mp hc
      have h : 2 ∣ c^2 := by
        have h2 : 2 ∣ c^2 + 4*n := (show 2 ∣ 4*r from ⟨2*r, by ring⟩).trans hd
        exact (Nat.dvd_add_iff_left (show 2 ∣ 4*n from ⟨2*n, by ring⟩)).mpr h2
      have := Nat.prime_two.dvd_of_dvd_pow h
      exact ⟨by omega, by have := Finset.mem_range.mp hc; omega⟩
    obtain ⟨ha2, hal⟩ := halve ha
    obtain ⟨hb2, hbl⟩ := halve hb
    have heq := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hal, ZMod.val_natCast_of_lt hbl] at heq
    omega
  · intro t ht
    have ht0 := (Finset.mem_filter.mp ht).2
    have hd : r ∣ t.val^2 + n := by
      rw [← ZMod.natCast_eq_zero_iff _ r, Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val]
      exact ht0
    refine ⟨2*t.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := ZMod.val_lt t; omega), ?_⟩, ?_⟩
    · rw [show (2*t.val)^2 + 4*n = 4*(t.val^2 + n) by ring]
      exact mul_dvd_mul_left 4 hd
    · rw [Nat.mul_div_cancel_left _ (by decide), ZMod.natCast_zmod_val]

lemma rootCount_four_one (n : ℕ) : rootCount (4*n) 1 = 1 := by
  rw [rootCount_four]
  have h (x : ZMod 1) : x ^ 2 + (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [h]

lemma rootCount_four_prime_pos {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    1 ≤ rootCount (4*n) p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [rootCount_four]
  apply Finset.card_pos.mpr
  exact ⟨0, by simp [(ZMod.natCast_eq_zero_iff n p).mpr hpn]⟩

lemma rootCount_four_mul (d m n : ℕ) (hcop : Nat.Coprime m n)
    (hm : 0 < m) (hn : 0 < n) :
    rootCount (4*d) (m*n) = rootCount (4*d) m * rootCount (4*d) n := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m*n) := ⟨mul_ne_zero hm.ne' hn.ne'⟩
  rw [rootCount_four, rootCount_four, rootCount_four, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    have hr0 : r ^ 2 + (d : ZMod (m * n)) = 0 := (Finset.mem_filter.mp hr).2
    have he := congrArg e hr0
    rw [map_add, map_pow, map_natCast, map_zero] at he
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, by simpa using congrArg Prod.fst he⟩,
      ⟨Finset.mem_univ _, by simpa using congrArg Prod.snd he⟩⟩
  · intro r₁ _ r₂ _ heq; exact e.injective heq
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
    apply e.injective
    rw [map_add, map_pow, map_natCast, map_zero, e.apply_symm_apply]
    exact Prod.ext (by simpa using hp.1.2) (by simpa using hp.2.2)

lemma rootCount_four_prime_pow {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnpd : ¬ p ∣ d) (k : ℕ) (hk : 1 ≤ k) :
    letI : Fact p.Prime := ⟨hp⟩
    rootCount (4*d) (p^k) = if legendreSym p (-(d : ℤ)) = 1 then 2 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Count roots of r² + d = 0 in ZMod (p^k) by induction on k ≥ 1
  have hcount : ∀ m : ℕ, 1 ≤ m →
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      (Finset.univ.filter fun r : ZMod (p ^ m) => r ^ 2 + (d : ZMod (p ^ m)) = 0).card =
        if legendreSym p (-(d : ℤ)) = 1 then 2 else 0 := by
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction j with
    | zero =>
      dsimp only
      have hrew : ∀ (q : ℕ) [NeZero q], q = p →
          (Finset.univ.filter fun r : ZMod q => r ^ 2 + (d : ZMod q) = 0).card =
          (Finset.univ.filter fun r : ZMod p => r ^ 2 + (d : ZMod p) = 0).card := by
        rintro q _ rfl; rfl
      have : NeZero (p ^ (0 + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      rw [hrew (p ^ (0 + 1)) (by simp)]
      have hdne : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        intro h; apply hnpd
        push_cast at h
        have h0 : ((d : ℕ) : ZMod p) = 0 := by linear_combination -h
        exact (ZMod.natCast_eq_zero_iff d p).mp h0
      by_cases hleg : legendreSym p (-(d : ℤ)) = 1
      · rw [if_pos hleg]
        have hsq : IsSquare ((-(d : ℤ) : ℤ) : ZMod p) := (legendreSym.eq_one_iff p hdne).mp hleg
        obtain ⟨u, hu⟩ := hsq
        have hune : u ≠ 0 := by intro h; subst h; rw [mul_zero] at hu; exact hdne hu
        have hune_neg : u ≠ -u := by
          intro h
          have h2u : (2 : ZMod p) * u = 0 := by linear_combination h
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
          exact hune ((mul_eq_zero.mp h2u).resolve_left h2ne)
        have hset : (Finset.univ.filter fun r : ZMod p => r ^ 2 + (d : ZMod p) = 0) = {u, -u} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          have hu2 : u ^ 2 = -(d : ZMod p) := by
            push_cast at hu; linear_combination -hu
          constructor
          · intro hr
            have hsq_eq : r ^ 2 = u ^ 2 := by linear_combination hr - hu2
            exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
          · rintro (rfl | rfl) <;> linear_combination hu2
        rw [hset, Finset.card_pair hune_neg]
      · rw [if_neg hleg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ hr
        apply hleg
        rw [legendreSym.eq_one_iff p hdne]
        refine ⟨r, ?_⟩
        push_cast; linear_combination -hr
    | succ j ih =>
      have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have : NeZero (p ^ (j + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      rw [← ih (by omega)]
      -- Hensel lifting bijection between roots mod p^(j+2) and roots mod p^(j+1)
      let proj : ZMod (p ^ (j + 2)) →+* ZMod (p ^ (j + 1)) :=
        ZMod.castHom (pow_dvd_pow p (by omega)) (ZMod (p ^ (j + 1)))
      have h2p : Nat.Coprime (2 : ℕ) p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
      refine Finset.card_bij (fun r _ => proj r) ?_ ?_ ?_
      · intro r hr
        have hr0 : r ^ 2 + (d : ZMod (p ^ (j + 2))) = 0 := (Finset.mem_filter.mp hr).2
        have hp0 := congrArg proj hr0
        rw [map_add, map_pow, map_natCast, map_zero] at hp0
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩
      · intro r₁ hr₁ r₂ hr₂ hproj
        have h1 : r₁ ^ 2 + (d : ZMod (p ^ (j + 2))) = 0 := (Finset.mem_filter.mp hr₁).2
        have h2 : r₂ ^ 2 + (d : ZMod (p ^ (j + 2))) = 0 := (Finset.mem_filter.mp hr₂).2
        -- Write r₁.val and r₂.val: since proj r₁ = proj r₂, p^(j+1) ∣ (r₁.val - r₂.val) in ℤ
        have hdvd_diff : (p ^ (j + 1) : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) := by
          rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have h1' : (r₁.val : ZMod (p ^ (j + 1))) = proj r₁ := by
            rw [← map_natCast proj, ZMod.natCast_zmod_val]
          have h2' : (r₂.val : ZMod (p ^ (j + 1))) = proj r₂ := by
            rw [← map_natCast proj, ZMod.natCast_zmod_val]
          rw [h1', h2', hproj, sub_self]
        obtain ⟨t, ht⟩ := hdvd_diff
        have hdiff_sq : (p ^ (j + 2) : ℤ) ∣ (r₁.val : ℤ) ^ 2 - (r₂.val : ℤ) ^ 2 := by
          rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          linear_combination h1 - h2
        have hfac : (r₁.val : ℤ) ^ 2 - (r₂.val : ℤ) ^ 2 =
            (p ^ (j + 1) : ℤ) * t * ((r₁.val : ℤ) + (r₂.val : ℤ)) := by
          linear_combination ((r₁.val : ℤ) + (r₂.val : ℤ)) * ht
        rw [hfac, pow_succ] at hdiff_sq
        have hp_dvd_prod : (p : ℤ) ∣ t * ((r₁.val : ℤ) + (r₂.val : ℤ)) := by
          obtain ⟨w, hw⟩ := hdiff_sq
          have hpne : ((p : ℤ) ^ (j + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
          refine ⟨w, mul_left_cancel₀ hpne ?_⟩
          linear_combination hw
        have hnp_sum : ¬ (p : ℤ) ∣ (r₁.val : ℤ) + (r₂.val : ℤ) := by
          intro hsum
          have hp_r2 : (p : ℤ) ∣ 2 * (r₂.val : ℤ) := by
            have hd2 : (p : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) :=
              dvd_trans (dvd_pow_self (p : ℤ) (by omega)) ⟨t, ht⟩
            have : 2 * (r₂.val : ℤ) = ((r₁.val : ℤ) + (r₂.val : ℤ)) - ((r₁.val : ℤ) - (r₂.val : ℤ)) := by ring
            rw [this]; exact dvd_sub hsum hd2
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have hp_r2' : (p : ℤ) ∣ (r₂.val : ℤ) := by
            rcases hpZ.dvd_mul.mp hp_r2 with h2 | hr2
            · exfalso; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h2))
            · exact hr2
          have hp_d : (p : ℤ) ∣ (r₂.val : ℤ) ^ 2 + (d : ℤ) := by
            have h2' : (p ^ (j + 2) : ℤ) ∣ (r₂.val : ℤ) ^ 2 + (d : ℤ) := by
              rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; exact h2
            exact dvd_trans (dvd_pow_self (p : ℤ) (by omega)) h2'
          have hpd : (p : ℤ) ∣ (d : ℤ) := by
            have := dvd_sub hp_d (dvd_pow hp_r2' two_ne_zero)
            simpa using this
          exact hnpd (Int.natCast_dvd_natCast.mp hpd)
        have hpt : (p : ℤ) ∣ t :=
          ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hp_dvd_prod).resolve_right hnp_sum
        have hdvd_full : ((p ^ (j + 2) : ℕ) : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) := by
          obtain ⟨t', rfl⟩ := hpt
          exact ⟨t', by push_cast; rw [ht, pow_succ]; ring⟩
        have h0 : (((r₁.val : ℤ) - (r₂.val : ℤ) : ℤ) : ZMod (p ^ (j + 2))) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_full
        push_cast at h0; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
        exact sub_eq_zero.mp h0
      · intro s hs
        have hs0 : s ^ 2 + (d : ZMod (p ^ (j + 1))) = 0 := (Finset.mem_filter.mp hs).2
        have hdvd_s : (p ^ (j + 1) : ℤ) ∣ (s.val : ℤ) ^ 2 + (d : ℤ) := by
          rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; exact hs0
        obtain ⟨q, hq⟩ := hdvd_s
        -- Solve 2 * s.val * t + q ≡ 0 (mod p)
        have hs_ne : (2 * (s.val : ZMod p)) ≠ 0 := by
          intro h0
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
          have hs_p : (s.val : ZMod p) = 0 := (mul_eq_zero.mp h0).resolve_left h2ne
          have hp_s : (p : ℤ) ∣ (s.val : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using hs_p)
          have hp_sd : (p : ℤ) ∣ (s.val : ℤ) ^ 2 + (d : ℤ) :=
            dvd_trans (dvd_pow_self (p : ℤ) (by omega)) ⟨q, hq⟩
          have hp_d : (p : ℤ) ∣ (d : ℤ) := by
            have := dvd_sub hp_sd (dvd_pow hp_s two_ne_zero); simpa using this
          exact hnpd (Int.natCast_dvd_natCast.mp hp_d)
        let tZ : ZMod p := -((q : ZMod p)) * (2 * (s.val : ZMod p))⁻¹
        let rInt : ℤ := (s.val : ℤ) + (tZ.val : ℤ) * (p ^ (j + 1) : ℤ)
        refine ⟨(rInt : ZMod (p ^ (j + 2))), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hr_sq : ((p ^ (j + 2) : ℕ) : ℤ) ∣ rInt ^ 2 + (d : ℤ) := by
            have hlin : (p : ℤ) ∣ q + 2 * (s.val : ℤ) * (tZ.val : ℤ) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rw [ZMod.natCast_zmod_val]
              dsimp only [tZ]
              have : 2 * (s.val : ZMod p) * (-(q : ZMod p) * (2 * (s.val : ZMod p))⁻¹) = -(q : ZMod p) := by
                rw [mul_comm (-(q : ZMod p)), ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
              linear_combination this
            obtain ⟨u, hu⟩ := hlin
            refine ⟨u + (tZ.val : ℤ) ^ 2 * (p ^ j : ℤ), ?_⟩
            dsimp only [rInt]
            have hp2eq : (p ^ (j + 2) : ℤ) = (p ^ (j + 1) : ℤ) * (p : ℤ) := by rw [pow_succ]
            have hp2eq2 : (p ^ (j + 1) : ℤ) ^ 2 = (p ^ (j + 2) : ℤ) * (p ^ j : ℤ) := by
              rw [← pow_mul, ← pow_add]; congr 1; omega
            push_cast
            linear_combination hq + (p ^ (j + 1) : ℤ) * hu + (tZ.val : ℤ) ^ 2 * hp2eq2 - u * hp2eq
          have h0 : ((rInt ^ 2 + (d : ℤ) : ℤ) : ZMod (p ^ (j + 2))) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr_sq
          push_cast at h0; exact h0
        · rw [map_intCast]
          dsimp only [rInt]
          push_cast
          rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero]
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [rootCount_four, hcount k hk]


end E940.ClassNumber.BQF
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8146a662632a1ef9bf08f170cb3c53294bc9a278/proofs/Erdos940.erdos_940.variants.three_powerful.R1.H2.R1.H1.lean (via LTS Wiki)

namespace E940.ClassNumber.BQF

open Finset

private lemma alternating_sum (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hev : Even (r + r) := ⟨r, rfl⟩
      have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
      have hpow : (-1 : ℝ) ^ (r + r + 1) = -1 := by
        rw [pow_succ, show r + r = 2 * r by omega, pow_mul]; norm_num
      simp [hev, hnev, hpow]
    · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
      have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
      have hpow : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
        rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
      simp [hev, hnev, hpow]

lemma conv_le_sum_sq_div_rootCount (d n : ℕ) (hd : d % 4 = 2) (hn : 1 ≤ n) :
    (∑ k ∈ n.divisors, (ChowlaCharacter.character d k).re) ≤
      ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount (4*d) (n / m ^ 2) : ℝ) := by
  -- Define both sides as ArithmeticFunctions and verify multiplicativity + prime power equality!
  let f : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else
    ∑ j ∈ k.divisors, ((ChowlaCharacter.character d j).re : ℝ), by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else
    ∑ m ∈ k.divisors.filter (fun m => m ^ 2 ∣ k), (rootCount (4*d) (k / m ^ 2) : ℝ), by simp⟩
  have h1 : f n = ∑ k ∈ n.divisors, ((ChowlaCharacter.character d k).re : ℝ) := by simp [f, show n ≠ 0 by omega]
  have h2 : g n = ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount (4*d) (n / m ^ 2) : ℝ) := by
    simp [g, show n ≠ 0 by omega]
  have hf_mult : f.IsMultiplicative := by
    refine ⟨by simp [f, ChowlaCharacter.symbol], fun {a b} hcop => ?_⟩
    by_cases ha : a = 0
    · subst ha; simp [f]
    · by_cases hb : b = 0
      · subst hb; simp [f]
      · simp only [f, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
        have hdiv_eq : (a * b).divisors = (a.divisors ×ˢ b.divisors).image fun p => p.1 * p.2 := by
          ext m
          simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
          constructor
          · intro ⟨hm, _⟩
            refine ⟨Nat.gcd m a, Nat.gcd m b, ⟨⟨Nat.gcd_dvd_right m a, ha⟩, ⟨Nat.gcd_dvd_right m b, hb⟩⟩, ?_⟩
            have hmul : Nat.gcd m a * Nat.gcd m b = Nat.gcd m (a * b) := (hcop.gcd_mul m).symm
            rw [hmul, Nat.gcd_eq_left hm]
          · rintro ⟨m₁, m₂, ⟨⟨h1, _⟩, ⟨h2, _⟩⟩, rfl⟩
            exact ⟨mul_dvd_mul h1 h2, mul_ne_zero ha hb⟩
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
            ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
          have h1a := (Nat.mem_divisors.mp hp₁.1).1
          have h1b := (Nat.mem_divisors.mp hp₁.2).1
          have h2a := (Nat.mem_divisors.mp hp₂.1).1
          have h2b := (Nat.mem_divisors.mp hp₂.2).1
          have hd1 : p₁.1 ∣ p₂.1 := ((hcop.coprime_dvd_left h1a).coprime_dvd_right h2b).dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
          have hd2 : p₂.1 ∣ p₁.1 := ((hcop.coprime_dvd_left h2a).coprime_dvd_right h1b).dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
          have heq1 : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
          have hp1pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos h1a (Nat.pos_of_ne_zero ha)
          have heq2 : p₁.2 = p₂.2 := mul_left_cancel₀ hp1pos.ne' (by dsimp only at heq; rw [← heq1] at heq; exact heq)
          exact Prod.ext heq1 heq2
        rw [hdiv_eq, Finset.sum_image hinj, Finset.sum_product]
        have : ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, ((ChowlaCharacter.character d (x*y : ℕ)).re : ℝ) =
            ∑ x ∈ a.divisors, ((ChowlaCharacter.character d x).re : ℝ) * ∑ y ∈ b.divisors, ((ChowlaCharacter.character d y).re : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by
            simp only [Nat.cast_mul, map_mul, Complex.mul_re,
              E940.Siegel.real_char_im_eq_zero (ChowlaCharacter.character_sq d), mul_zero, sub_zero]
        rw [this, ← Finset.sum_mul]
  have hg_mult : g.IsMultiplicative := by
    refine ⟨?_, fun {a b} hcop => ?_⟩
    · simp only [g, ArithmeticFunction.coe_mk, one_ne_zero, ↓reduceIte, Nat.divisors_one]
      rw [show (({1} : Finset ℕ).filter fun m => m ^ 2 ∣ 1) = {1} by decide,
        Finset.sum_singleton, one_pow, Nat.div_one, rootCount_four_one d, Nat.cast_one]
    by_cases ha : a = 0
    · subst ha; simp [g]
    · by_cases hb : b = 0
      · subst hb; simp [g]
      · simp only [g, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
        have hbij : ((a * b).divisors.filter fun m => m ^ 2 ∣ a * b) =
            ((a.divisors.filter fun m₁ => m₁ ^ 2 ∣ a) ×ˢ (b.divisors.filter fun m₂ => m₂ ^ 2 ∣ b)).image
              fun p => p.1 * p.2 := by
          ext m
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
          constructor
          · intro ⟨⟨hmd, _⟩, hm2⟩
            set m₁ := Nat.gcd m a
            set m₂ := Nat.gcd m b
            have hm12 : m₁ * m₂ = m := by rw [← hcop.gcd_mul m, Nat.gcd_eq_left hmd]
            have hm₁a : m₁ ∣ a := Nat.gcd_dvd_right m a
            have hm₂b : m₂ ∣ b := Nat.gcd_dvd_right m b
            rw [← hm12] at hm2
            have hm₁2 : m₁ ^ 2 ∣ a := (hcop.coprime_dvd_left hm₁a |>.pow_left 2).dvd_of_dvd_mul_right
              (dvd_trans ⟨m₂ ^ 2, by ring⟩ hm2)
            have hm₂2 : m₂ ^ 2 ∣ b := (hcop.symm.coprime_dvd_left hm₂b |>.pow_left 2).dvd_of_dvd_mul_left
              (dvd_trans ⟨m₁ ^ 2, by ring⟩ hm2)
            exact ⟨m₁, m₂, ⟨⟨⟨hm₁a, ha⟩, hm₁2⟩, ⟨⟨hm₂b, hb⟩, hm₂2⟩⟩, hm12⟩
          · rintro ⟨m₁, m₂, ⟨⟨⟨hm₁a, _⟩, hm₁2⟩, ⟨⟨hm₂b, _⟩, hm₂2⟩⟩, rfl⟩
            exact ⟨⟨mul_dvd_mul hm₁a hm₂b, mul_ne_zero ha hb⟩,
              by rw [mul_pow]; exact mul_dvd_mul hm₁2 hm₂2⟩
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
            (((a.divisors.filter fun m₁ => m₁ ^ 2 ∣ a) ×ˢ (b.divisors.filter fun m₂ => m₂ ^ 2 ∣ b) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
          have h1a := (Nat.mem_divisors.mp hp₁.1.1).1
          have h1b := (Nat.mem_divisors.mp hp₁.2.1).1
          have h2a := (Nat.mem_divisors.mp hp₂.1.1).1
          have h2b := (Nat.mem_divisors.mp hp₂.2.1).1
          have hcop12 : Nat.Coprime p₁.1 p₂.2 := (hcop.coprime_dvd_left h1a).coprime_dvd_right h2b
          have hcop21 : Nat.Coprime p₂.1 p₁.2 := (hcop.coprime_dvd_left h2a).coprime_dvd_right h1b
          have hd1 : p₁.1 ∣ p₂.1 := hcop12.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
          have hd2 : p₂.1 ∣ p₁.1 := hcop21.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
          have heq1 : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
          have hp1pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos h1a (Nat.pos_of_ne_zero ha)
          have heq2 : p₁.2 = p₂.2 := mul_left_cancel₀ hp1pos.ne' (by dsimp only at heq; rw [← heq1] at heq; exact heq)
          exact Prod.ext heq1 heq2
        rw [hbij, Finset.sum_image hinj, Finset.sum_product]
        have hterm : ∀ m₁ ∈ a.divisors.filter (fun m => m ^ 2 ∣ a),
            ∀ m₂ ∈ b.divisors.filter (fun m => m ^ 2 ∣ b),
              (rootCount (4*d) (a * b / (m₁ * m₂) ^ 2) : ℝ) =
                (rootCount (4*d) (a / m₁ ^ 2) : ℝ) * (rootCount (4*d) (b / m₂ ^ 2) : ℝ) := by
          intro m₁ hm₁ m₂ hm₂
          obtain ⟨h1d, h12⟩ := Finset.mem_filter.mp hm₁
          obtain ⟨h2d, h22⟩ := Finset.mem_filter.mp hm₂
          obtain ⟨a', ha'⟩ := h12
          obtain ⟨b', hb'⟩ := h22
          have hm1pos : 0 < m₁ ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h1d).1 (Nat.pos_of_ne_zero ha)) 2
          have hm2pos : 0 < m₂ ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h2d).1 (Nat.pos_of_ne_zero hb)) 2
          have ha'pos : 0 < a' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ha'; exact ha ha'
          have hb'pos : 0 < b' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hb'; exact hb hb'
          have hdiv1 : a / m₁ ^ 2 = a' := by rw [ha', Nat.mul_div_cancel_left _ hm1pos]
          have hdiv2 : b / m₂ ^ 2 = b' := by rw [hb', Nat.mul_div_cancel_left _ hm2pos]
          have hdiv12 : a * b / (m₁ * m₂) ^ 2 = a' * b' := by
            rw [ha', hb', mul_pow, show m₁ ^ 2 * a' * (m₂ ^ 2 * b') = (m₁ ^ 2 * m₂ ^ 2) * (a' * b') by ring,
              Nat.mul_div_cancel_left _ (Nat.mul_pos hm1pos hm2pos)]
          have hcop' : Nat.Coprime a' b' :=
            (hcop.coprime_dvd_left ⟨m₁ ^ 2, by rw [ha', mul_comm]⟩).coprime_dvd_right ⟨m₂ ^ 2, by rw [hb', mul_comm]⟩
          rw [hdiv1, hdiv2, hdiv12, rootCount_four_mul d a' b' hcop' ha'pos hb'pos, Nat.cast_mul]
        rw [Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => hterm m₁ hm₁ m₂ hm₂]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

  let χ := ChowlaCharacter.character d
  have hpp (p k : ℕ) (hp : p.Prime) : 0 ≤ f (p^k) ∧ f (p^k) ≤ g (p^k) := by
    have hfval : f (p^k) = ∑ j ∈ (p^k).divisors, (χ j).re := by simp [f, χ, hp.ne_zero]
    have hgval : g (p^k) = ∑ m ∈ (p^k).divisors.filter (fun m => m ^ 2 ∣ p^k),
        (rootCount (4*d) (p^k / m^2) : ℝ) := by simp [g, hp.ne_zero]
    have hdiv_pk : (p ^ k).divisors = (Finset.range (k + 1)).image (p ^ ·) := by
      rw [Nat.divisors_prime_pow hp, Finset.map_eq_image]; rfl
    have hflhs : ∑ j ∈ (p ^ k).divisors, (χ j).re =
        ∑ i ∈ Finset.range (k + 1), (χ p).re ^ i := by
      rw [hdiv_pk, Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Nat.cast_pow, map_pow]
        have hreal : χ (p : ZMod (4*d)) = ((χ p).re : ℂ) :=
          Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using
            (E940.Siegel.real_char_im_eq_zero (ChowlaCharacter.character_sq d) (p : ZMod (4*d))).1)
        nth_rw 1 [hreal]
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hgrhs : ∑ m ∈ (p ^ k).divisors.filter (fun m => m ^ 2 ∣ p ^ k), (rootCount (4*d) (p ^ k / m ^ 2) : ℝ) =
        ∑ j ∈ Finset.range (k / 2 + 1), (rootCount (4*d) (p ^ (k - 2 * j)) : ℝ) := by
      have hfilt : (p ^ k).divisors.filter (fun m => m ^ 2 ∣ p ^ k) =
          (Finset.range (k / 2 + 1)).image (p ^ ·) := by
        ext m
        simp only [Finset.mem_filter, hdiv_pk, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, h2⟩
          rw [← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
          exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨j, by omega, rfl⟩, by rw [← pow_mul]; exact pow_dvd_pow p (by omega)⟩
      rw [hfilt, Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [← pow_mul, Nat.pow_div (by omega) hp.pos, mul_comm j 2]
    rw [hfval, hgval, hflhs, hgrhs]
    by_cases hpd : p ∣ d
    · have hzero : (χ p).re = 0 := by
        change (ChowlaCharacter.character d p).re = 0
        rw [ChowlaCharacter.character_nat, ChowlaCharacter.symbol_eq_zero_of_not_coprime]
        · simp
        · exact fun hcop => (hp.coprime_iff_not_dvd.mp hcop) (hpd.trans (dvd_mul_left d 4))
      rw [hzero, show (∑ i ∈ Finset.range (k+1), (0 : ℝ)^i) = 1 by
        rw [Finset.sum_eq_single 0] <;> simp (config := {contextual := true}) [zero_pow]]
      refine ⟨zero_le_one, ?_⟩
      have hlast := Finset.single_le_sum
        (f := fun j => (rootCount (4*d) (p ^ (k - 2*j)) : ℝ))
        (fun j _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (show k/2 < k/2+1 by omega))
      refine le_trans ?_ hlast
      have hpar : k - 2 * (k/2) = 0 ∨ k - 2 * (k/2) = 1 := by omega
      rcases hpar with h | h
      · simp [h, rootCount_four_one]
      · rw [h, pow_one]
        exact_mod_cast rootCount_four_prime_pos hp hpd
    · have hp2 : p ≠ 2 := by intro e; subst p; apply hpd; omega
      have : Fact p.Prime := ⟨hp⟩
      have hval : (χ p).re = legendreSym p (-(d : ℤ)) := by
        simp [χ, ChowlaCharacter.character_prime hp2]
      rw [hval]
      have hnz : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        push_cast
        exact neg_ne_zero.mpr (fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h))
      rcases legendreSym.eq_one_or_neg_one p hnz with h1 | hm
      · rw [h1, Int.cast_one]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        refine ⟨by positivity, ?_⟩
        apply le_of_eq
        rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [show (r + r) / 2 = r by omega, Finset.sum_range_succ,
            show r + r - 2 * r = 0 by omega, pow_zero, rootCount_four_one]
          have hrest : ∑ j ∈ Finset.range r, (rootCount (4*d) (p ^ (r + r - 2 * j)) : ℝ) = 2 * (r : ℝ) := by
            have : ∀ j ∈ Finset.range r, (rootCount (4*d) (p ^ (r + r - 2 * j)) : ℝ) = 2 := by
              intro j hj
              rw [Finset.mem_range] at hj
              rw [rootCount_four_prime_pow hp hp2 hpd _ (by omega), if_pos h1]
              norm_num
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
          rw [hrest]; push_cast; ring
        · rw [show (2 * r + 1) / 2 = r by omega]
          have hall : ∀ j ∈ Finset.range (r + 1), (rootCount (4*d) (p ^ (2 * r + 1 - 2 * j)) : ℝ) = 2 := by
            intro j hj
            rw [Finset.mem_range] at hj
            rw [rootCount_four_prime_pow hp hp2 hpd _ (by omega), if_pos h1]
            norm_num
          rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
      · rw [hm, Int.cast_neg, Int.cast_one, alternating_sum]
        refine ⟨by split <;> norm_num, ?_⟩
        split
        · rename_i hk
          obtain ⟨r, rfl⟩ := hk
          have hlast := Finset.single_le_sum
            (f := fun j => (rootCount (4*d) (p ^ (r+r - 2*j)) : ℝ))
            (fun j _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (show r < (r+r)/2+1 by omega))
          simpa [show r+r-2*r = 0 by omega, rootCount_four_one] using hlast
        · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

  rw [← h1, ← h2, hf_mult.multiplicative_factorization f (by omega),
    hg_mult.multiplicative_factorization g (by omega)]
  exact Finset.prod_le_prod
    (fun p hp => (hpp p (n.factorization p) (Nat.prime_of_mem_primeFactors (by simpa using hp))).1)
    (fun p hp => (hpp p (n.factorization p) (Nat.prime_of_mem_primeFactors (by simpa using hp))).2)

end E940.ClassNumber.BQF
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8146a662632a1ef9bf08f170cb3c53294bc9a278/proofs/oeis-a397047.R1.H1.lean#L2384-L2483 (via LTS Wiki)

open scoped BigOperators

namespace P259

/-- A geometric sequence dominates the successor function with an elementary constant. -/
lemma exists_successor_le_geometric {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, (k + 1 : ℝ) ≤ A * b ^ k := by
  let A : ℝ := max 1 (1 / (b - 1))
  have hA : 1 ≤ A := le_max_left _ _
  have hAδ : 1 ≤ A * (b - 1) := by
    apply (div_le_iff₀ (by linarith : 0 < b - 1)).mp
    exact le_max_right _ _
  refine ⟨A, hA, ?_⟩
  intro k
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hbern := one_add_mul_sub_le_pow (by linarith : -1 ≤ b) k
  calc
    (k + 1 : ℝ) ≤ A * (1 + (k : ℝ) * (b - 1)) := by nlinarith only [hA, hAδ, hk]
    _ ≤ A * b ^ k := mul_le_mul_of_nonneg_left hbern (by linarith)

/-- A finite prime threshold absorbs every exponent factor at large primes. -/
lemma exists_rpow_prime_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 : ℝ) ^ ε⁻¹)
  refine ⟨M, ?_⟩
  intro p hp
  have hMp : (M : ℝ) ≤ p := by exact_mod_cast hp
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    (hM.trans hMp) hε.le
  simpa only [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 2) hε.ne'] using hle

lemma prime_power_exponent_bound {ε A : ℝ} (hε : 0 < ε)
    (hA : 1 ≤ A) (hsmall : ∀ k : ℕ, (k + 1 : ℝ) ≤ A * ((2 : ℝ) ^ ε) ^ k)
    (M : ℕ) (hM : ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k + 1 : ℝ) ≤ (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ k := by
  by_cases hpm : p < M
  · rw [if_pos hpm]
    apply (hsmall k).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) _ k
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) hε.le
  · rw [if_neg hpm, one_mul]
    calc
      (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).succ_le
      _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) (hM p (by omega)) k

lemma prod_small_prime_constants_le (n M : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    (∏ p ∈ n.primeFactors, if p < M then A else 1) ≤ A ^ M := by
  have hcard : (n.primeFactors.filter (fun p => p < M)).card ≤ M := by
    calc
      _ ≤ (Finset.range M).card := Finset.card_le_card (by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = M := Finset.card_range M
  calc
    (∏ p ∈ n.primeFactors, if p < M then A else 1) =
        A ^ (n.primeFactors.filter (fun p => p < M)).card := by
      rw [Finset.prod_ite]
      simp
    _ ≤ A ^ M := pow_le_pow_right₀ hA hcard

lemma prod_prime_factor_rpow (n : ℕ) (hn : n ≠ 0) (ε : ℝ) :
    (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) = (n : ℝ) ^ ε := by
  have hterm (p : ℕ) : ((p : ℝ) ^ ε) ^ n.factorization p =
      ((p : ℝ) ^ n.factorization p) ^ ε := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
      mul_comm ε (n.factorization p : ℝ), Real.rpow_natCast_mul (Nat.cast_nonneg p)]
  simp_rw [hterm]
  rw [Real.finsetProd_rpow _ _ (by intro p hp; positivity)]
  congr 1
  exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm

/-- The elementary subpower divisor bound, valid with an arbitrary positive exponent. -/
lemma exists_card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨A, hA, hsmall⟩ := exists_successor_le_geometric
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε)
  obtain ⟨M, hM⟩ := exists_rpow_prime_threshold hε
  refine ⟨A ^ M, pow_pos (by linarith) _, ?_⟩
  intro n hn
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1 : ℝ) ≤
        (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
    prime_power_exponent_bound hε hA hsmall M hM (Nat.prime_of_mem_primeFactors hp) _
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := by
      rw [Nat.card_divisors hn.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
      exact Finset.prod_le_prod (fun p hp => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, if p < M then A else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, prod_prime_factor_rpow n hn.ne']
    _ ≤ A ^ M * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right (prod_small_prime_constants_le n M A hA)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)

end P259

namespace ChowlaCharacter

open Finset Complex

lemma euler_factor_lower_bound {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) (hne : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    (DirichletCharacter.LFunction χ 1).re / N.divisors.card ≤
      (DirichletCharacter.LFunction (DirichletCharacter.changeLevel hMN χ) 1).re := by
  have him := E940.Siegel.LFunction_im_eq_zero_of_real hne hsq (x := 1) one_pos
  have hpos := E940.Siegel.LFunction_re_pos_of_one_le hne hsq (x := 1) le_rfl
  have hL : DirichletCharacter.LFunction χ 1 = ((DirichletCharacter.LFunction χ 1).re : ℂ) :=
    Complex.ext (by simp) (by simpa using him)
  rw [DirichletCharacter.LFunction_changeLevel hMN χ (Or.inl hne)]
  have heq : (∏ p ∈ N.primeFactors, (1 - χ (p : ZMod M) * (p : ℂ)^(-(1 : ℂ)))) =
      ((∏ p ∈ N.primeFactors, (1 - (χ (p : ZMod M)).re / (p : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hreal : χ (p : ZMod M) = ((χ (p : ZMod M)).re : ℂ) :=
      Complex.ext (by simp) (by simp [E940.Siegel.real_char_im_eq_zero hsq])
    rw [Complex.cpow_neg_one, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    nth_rw 1 [hreal]
    ring
  rw [heq, hL, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by simpa using hpos.le)
  have hcard : (N.divisors.card : ℝ) = ∏ p ∈ N.primeFactors, (N.factorization p + 1 : ℝ) := by
    rw [Nat.card_divisors (NeZero.ne N)]
    push_cast
    rfl
  rw [hcard, ← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  have hk : (1 : ℝ) ≤ N.factorization p := by
    exact_mod_cast hprime.factorization_pos_of_dvd (NeZero.ne N) (Nat.dvd_of_mem_primeFactors hp)
  have hχ : (χ (p : ZMod M)).re ≤ 1 := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hsq (p : ZMod M) with h | h | h <;>
      rw [h] <;> norm_num
  calc
    (N.factorization p + 1 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith)
    _ ≤ 1 - (χ (p : ZMod M)).re / p := by
      have hd := (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr
        (show (χ (p : ZMod M)).re ≤ (1/2 : ℝ) * p by linarith)
      linarith

lemma lower_bound_all :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero (4*n)], n % 4 = 2 →
      c * ((4*n : ℕ) : ℝ) ^ (-(1/4) : ℝ) ≤
        (DirichletCharacter.LFunction (character n) 1).re := by
  obtain ⟨C, hC, hSiegel⟩ := siegel_squarefree (1/8) (by norm_num)
  obtain ⟨D, hD, hDiv⟩ := P259.exists_card_divisors_le_rpow (ε := 1/8) (by norm_num)
  refine ⟨C/D, div_pos hC hD, ?_⟩
  intro n _ hmod
  have hn : 0 < n := by omega
  obtain ⟨m, s, hm, hs, he, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hmodm : m % 4 = 2 := by
    have h : n % 4 = ((s % 4)^2 * (m % 4)) % 4 := by
      rw [← he, Nat.mul_mod, Nat.pow_mod]
      simp
    have hsmod : s%4 = 0 ∨ s%4 = 1 ∨ s%4 = 2 ∨ s%4 = 3 := by omega
    rcases hsmod with h0 | h1 | h2 | h3
    · simp [h0] at h; omega
    · simp [h1] at h; omega
    · simp [h2] at h; omega
    · have hh : (3 : ℕ)^2 * (m % 4) % 4 = m % 4 := by
        norm_num
        omega
      rw [h3, hh] at h
      omega
  have hmn : 4*m ∣ 4*n := ⟨s^2, by rw [← he]; ring⟩
  have : NeZero (4*m) := ⟨by omega⟩
  have hnR : (0 : ℝ) < ((4*n : ℕ) : ℝ) := by positivity
  have hmono : ((4*n : ℕ) : ℝ) ^ (-(1/8) : ℝ) ≤ ((4*m : ℕ) : ℝ) ^ (-(1/8) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < 4*n) hmn) (by norm_num)
  have hLm := (mul_le_mul_of_nonneg_left hmono hC.le).trans (hSiegel m hsf hmodm)
  have hDle := hDiv (4*n) (by omega)
  have hcardpos : (0 : ℝ) < (4*n).divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
  have hEuler := euler_factor_lower_bound hmn (character m) (character_ne_one hm) (character_sq m)
  rw [← character_eq_changeLevel he] at hEuler
  refine le_trans ?_ hEuler
  calc
    C / D * ((4*n : ℕ) : ℝ) ^ (-(1/4) : ℝ) =
        (C * ((4*n : ℕ) : ℝ) ^ (-(1/8) : ℝ)) / (D * ((4*n : ℕ) : ℝ) ^ (1/8 : ℝ)) := by
      have hpow : ((4*n : ℕ) : ℝ) ^ (-(1/8) : ℝ) * ((4*n : ℕ) : ℝ) ^ (-(1/8) : ℝ) =
          ((4*n : ℕ) : ℝ) ^ (-(1/4) : ℝ) := by rw [← Real.rpow_add hnR]; norm_num
      rw [← hpow, Real.rpow_neg hnR.le (1/8 : ℝ)]
      ring
    _ ≤ (DirichletCharacter.LFunction (character m) 1).re / (4*n).divisors.card :=
      div_le_div₀ ((mul_nonneg hC.le (Real.rpow_nonneg hnR.le _)).trans hLm) hLm hcardpos hDle

end ChowlaCharacter

theorem mo_501319_case2Proof : OMA.R_mo_501319_R1.H2 := by
  classical
  obtain ⟨c, hc, hL⟩ := ChowlaCharacter.lower_bound_all
  obtain ⟨D, hD, hDiv⟩ := P259.exists_card_divisors_le_rpow (ε := 1/8) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge ((8 * D / c) ^ 8)
  refine (Set.finite_Iic N).subset ?_
  rintro n ⟨hn, hnmod, hnrep⟩
  have : NeZero (4*n) := ⟨by omega⟩
  let Q : ℝ := (4*n : ℕ)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hclass := E940.ClassNumber.BQF.class_number_lower_bound
    (d := 4*n) (by omega) (ChowlaCharacter.character n)
    (ChowlaCharacter.character_ne_one hn) (ChowlaCharacter.character_sq n)
    (fun r hr => E940.ClassNumber.BQF.conv_le_sum_sq_div_rootCount n r hnmod hr)
  have hupper : ((E940.ClassNumber.BQF.reducedForms (4*n)).card : ℝ) ≤ D * Q ^ (1/8 : ℝ) := by
    refine (Nat.cast_le.mpr (E940.ClassNumber.BQF.reducedForms_card_le_divisors hn hnrep)).trans
      ((hDiv n hn).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg n) (by dsimp [Q]; push_cast; linarith) (by norm_num)) hD.le))
  have hlower : c / 8 * Q ^ (1/4 : ℝ) ≤ ((E940.ClassNumber.BQF.reducedForms (4*n)).card : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (hL n hnmod) (div_nonneg (Real.sqrt_nonneg Q) (by norm_num : (0 : ℝ) ≤ 8))
    change Real.sqrt Q / 8 * (c * Q ^ (-(1/4) : ℝ)) ≤ _ at h
    rw [Real.sqrt_eq_rpow] at h hclass
    calc
      c / 8 * Q ^ (1/4 : ℝ) = Q ^ (1/2 : ℝ) / 8 * (c * Q ^ (-(1/4) : ℝ)) := by
        rw [show (1/4 : ℝ) = 1/2 + -(1/4) by norm_num, Real.rpow_add hQ]
        ring
      _ ≤ _ := h.trans hclass
  have hb : Q ^ (1/8 : ℝ) ≤ 8 * D / c := by
    have hh := hlower.trans hupper
    rw [show (1/4 : ℝ) = 1/8 + 1/8 by norm_num, Real.rpow_add hQ] at hh
    have hcQ := Real.rpow_pos_of_pos hQ (1/8 : ℝ)
    have hh' : (c / 8 * Q ^ (1/8 : ℝ)) * Q ^ (1/8 : ℝ) ≤ D * Q ^ (1/8 : ℝ) := by
      simpa only [mul_assoc] using hh
    have := (mul_le_mul_iff_of_pos_right hcQ).mp hh'
    rw [le_div_iff₀ hc]
    linarith
  have hQn : Q ≤ (N : ℝ) := by
    refine le_trans ?_ hN
    calc
      Q = (Q ^ (1/8 : ℝ)) ^ (8 : ℕ) := by
        rw [← Real.rpow_mul_natCast hQ.le]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hQ.le _) hb _
  exact Nat.cast_le.mp (show (n : ℝ) ≤ N by dsimp [Q] at hQn; push_cast at hQn; linarith)


theorem OMA.solution : type_of% @OMA.S_mo_501319.main :=
  OMA.R_mo_501319_R1.main mo_501319_case1Proof mo_501319_case2Proof
