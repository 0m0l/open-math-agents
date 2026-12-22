import OMAReductions.R_mo_501319_R1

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

theorem OMA.solution : OMA.R_mo_501319_R1.H1 := by
  intro n hn
  apply criterion_of_countLambert n hn
  exact prove_countLambert n
