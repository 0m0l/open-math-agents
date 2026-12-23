import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
A245212, odd four-prime branch: an independent height question and a
finite divisibility obstruction.

H1 asks only for a uniform bound on the prime powers at a given scale.
H2 asks for a bounded check on THREE local moment/geometric sums. The
last prime is determined by a ceiling, and only two divisibilities are
tested; no moment or geometric sum at this prime is used. They are
strictly weaker than the exact terminal equation on positive prefix data:
with X=1000726,Y=100000,Z=550385,g=2 one gets r=11,H=726,K=286, so
r^g divides H and H divides (g+1)K r^g, but 726(1+11+121) ≠ 3·286·121.

The divisor-sum bridge follows #143066, crediting @DomTheDeveloper.
The modulo-eight and not-all-even hypotheses are not needed by this route.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/- The following moment and divisor-sum bridge uses the merged parent
   (#143066, in turn crediting @DomTheDeveloper). -/
private lemma moment_mul (u v : ℕ) (hc : u.Coprime v) :
    (∑ d ∈ (u*v).divisors, d * d.divisors.card) =
    (∑ d ∈ u.divisors, d * d.divisors.card) * (∑ d ∈ v.divisors, d * d.divisors.card) := by
  let F : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta
  have hf : F.IsMultiplicative :=
    (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
  have he (n : ℕ) : F n = ∑ d ∈ n.divisors, d * d.divisors.card := by
    change ((ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta) n = _
    rw [ArithmeticFunction.mul_zeta_apply]
    simp only [pmul_apply, id_apply, sigma_zero_apply]
  simpa only [he] using hf.map_mul_of_coprime hc

private lemma moment_at_power (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^e).divisors, d * d.divisors.card) =
    ∑ j ∈ range (e+1), p^j*(j+1) := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.divisors_prime_pow hp, card_map, card_range]


private lemma equality_nat (n : ℕ) (hn : n ≠ 0) :
    OeisA245212.a n = (σ 1 n : ℤ) ↔
      (∑ d ∈ n.divisors, d*d.divisors.card) + σ 1 n = 2 * n * n.divisors.card := by
  have hs : (∑ d ∈ n.divisors, d*d.divisors.card) =
      n*n.divisors.card + ∑ d ∈ n.properDivisors, d*d.divisors.card := by
    calc
      _ = ∑ d ∈ insert n n.properDivisors, d*d.divisors.card := by rw [Nat.insert_self_properDivisors hn]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  rw [hs]
  unfold OeisA245212.a
  constructor
  · intro h
    zify
    linarith
  · intro h
    zify at h
    linarith


private theorem necessary_raw {p q r k e f g : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h3p : 3 < p) (hpq : p < q) (hqr : q < r)
    (h : OeisA245212.a (3^k*p^e*q^f*r^g) = (σ 1 (3^k*p^e*q^f*r^g) : ℤ)) :
    let A := fun x u : ℕ => ∑ j ∈ range (u+1), x^j*(j+1)
    let B := fun x u : ℕ => ∑ j ∈ range (u+1), x^j
    A 3 k*A p e*A q f*A r g + B 3 k*B p e*B q f*B r g =
      2*((k+1)*3^k*((e+1)*p^e)*((f+1)*q^f)*((g+1)*r^g)) := by
  dsimp only
  have cop (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a < b) (x y : ℕ) :
      (a^x).Coprime (b^y) :=
    (((Nat.coprime_primes ha hb).2 hab.ne).pow_left x).pow_right y
  have hc₁ := cop 3 p (by decide) hp h3p k e
  have hc₂ := (cop 3 q (by decide) hq (h3p.trans hpq) k f).mul_left (cop p q hp hq hpq e f)
  have hc₃ := ((cop 3 r (by decide) hr (h3p.trans (hpq.trans hqr)) k g).mul_left
    (cop p r hp hr (hpq.trans hqr) e g)).mul_left (cop q r hq hr hqr f g)
  have hn : 3^k*p^e*q^f*r^g ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide))
      (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hq.ne_zero)) (pow_ne_zero _ hr.ne_zero)
  have heq := (equality_nat _ hn).mp h
  simp only [moment_mul _ _ hc₁, moment_mul _ _ hc₂, moment_mul _ _ hc₃,
    isMultiplicative_sigma.map_mul_of_coprime hc₁,
    isMultiplicative_sigma.map_mul_of_coprime hc₂, isMultiplicative_sigma.map_mul_of_coprime hc₃,
    hc₁.card_divisors_mul, hc₂.card_divisors_mul, hc₃.card_divisors_mul] at heq
  have hcard (b i : ℕ) (hb : b.Prime) : (b^i).divisors.card = i+1 := by
    rw [Nat.divisors_prime_pow hb, card_map, card_range]
  rw [moment_at_power 3 k (by decide), moment_at_power p e hp,
    moment_at_power q f hq, moment_at_power r g hr,
    sigma_apply_prime_pow (show (3:ℕ).Prime by decide), sigma_apply_prime_pow hp,
    sigma_apply_prime_pow hq, sigma_apply_prime_pow hr,
    hcard 3 k (by decide), hcard p e hp, hcard q f hq, hcard r g hr] at heq

  simp only [mul_one] at heq
  convert heq using 1
  ring

private theorem euler {p q r k e f g : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h3p : 3 < p) (hpq : p < q) (hqr : q < r)
    (hk : 0 < k) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (h : 2*(3^k*p^e*q^f*r^g).totient < 3^k*p^e*q^f*r^g) :
    4*(p-1)*(q-1)*(r-1) < 3*p*q*r := by
  have cop (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a < b) (x y : ℕ) :
      (a^x).Coprime (b^y) :=
    (((Nat.coprime_primes ha hb).2 hab.ne).pow_left x).pow_right y
  have hc₁ := cop 3 p (by decide) hp h3p k e
  have hc₂ := (cop 3 q (by decide) hq (h3p.trans hpq) k f).mul_left (cop p q hp hq hpq e f)
  have hc₃ := ((cop 3 r (by decide) hr (h3p.trans (hpq.trans hqr)) k g).mul_left
    (cop p r hp hr (hpq.trans hqr) e g)).mul_left (cop q r hq hr hqr f g)
  rw [Nat.totient_mul hc₃,Nat.totient_mul hc₂,Nat.totient_mul hc₁,
    Nat.totient_prime_pow (show (3:ℕ).Prime by decide) hk,
    Nat.totient_prime_pow hp he,Nat.totient_prime_pow hq hf,Nat.totient_prime_pow hr hg] at h
  have fac (x i : ℕ) (hi : 0 < i) : x^i=x^(i-1)*x := by
    rw [←pow_succ,Nat.sub_add_cancel hi]
  rw [fac 3 k hk,fac p e he,fac q f hf,fac r g hg] at h
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (3^(k-1)*p^(e-1)*q^(f-1)*r^(g-1)))
  norm_num at h
  nlinarith only [h]

private lemma isolated {W a b c d : ℕ}
    (u : ℕ → ℕ → ℕ) (hu : ∀ T x, u T x = if T ≤ x then 1 else x) (hw : 1 ≤ W)
    (h : (∀ T : ℕ, T ≤ a ∨ T ≤ b ∨ T ≤ c ∨ T ≤ d →
      T < W * (u T a * u T b * u T c * u T d))) (hbc : b ≤ c) (hcd : c ≤ d) : a < W^8 := by
  by_contra! ha
  have e1 : W ≤ W^2 := Nat.le_self_pow (by decide) _
  have e2 : W^2 ≤ W^4 := Nat.pow_le_pow_right hw (by decide)
  have e3 : W^4 ≤ W^8 := Nat.pow_le_pow_right hw (by decide)
  have h4 := e3.trans ha
  have h2 := e2.trans h4
  have h1 := e1.trans h2
  have b1 : b < W := by
    by_contra! t
    have H := h W (Or.inl h1)
    simp only [hu,if_pos h1,if_pos t,if_pos (t.trans hbc),
      if_pos ((t.trans hbc).trans hcd),mul_one] at H
    exact lt_irrefl W H
  have tb {x T : ℕ} (hx : x < T) : u T x = x := by rw [hu, if_neg (not_le.mpr hx)]
  have c2 : c < W^2 := by
    by_contra! t
    have H := h _ (Or.inl h2)
    rw [tb (b1.trans_le e1)] at H
    simp only [hu,if_pos h2,if_pos t,if_pos (t.trans hcd),mul_one,one_mul] at H
    exact (Nat.not_lt_of_ge (show W*b ≤ W^2 by rw [pow_two]; exact Nat.mul_le_mul_left _ b1.le)) H
  have d4 : d < W^4 := by
    by_contra! t
    have H := h _ (Or.inl h4)
    rw [tb (b1.trans_le (e1.trans e2)),tb (c2.trans_le e2)] at H
    simp only [hu,if_pos h4,if_pos t,mul_one,one_mul] at H
    have e : W*(b*c) ≤ W^4 := calc
      _ ≤ W*(W*W^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul b1.le c2.le)
      _ = W^4 := by ring
    exact (Nat.not_lt_of_ge e) H
  have H := h _ (Or.inl ha)
  rw [tb (b1.trans_le (e1.trans (e2.trans e3))),tb (c2.trans_le (e2.trans e3)),
    tb (d4.trans_le e3)] at H
  simp only [hu,if_pos ha,one_mul] at H
  have e : W*(b*c*d) ≤ W^8 := calc
    _ ≤ W*(W*W^2*W^4) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul b1.le c2.le) d4.le)
    _ = W^8 := by ring
  exact (Nat.not_lt_of_ge e) H

private lemma frontOne {W a b c d : ℕ}
    (u : ℕ → ℕ → ℕ) (hu : ∀ T x, u T x = if T ≤ x then 1 else x) (hw : 1 ≤ W)
    (h : (∀ T : ℕ, T ≤ a ∨ T ≤ b ∨ T ≤ c ∨ T ≤ d →
      T < W * (u T a * u T b * u T c * u T d))) : a < W^8 := by
  have h' {i j k : ℕ} (hh : (∀ T : ℕ, T ≤ a ∨ T ≤ i ∨ T ≤ j ∨ T ≤ k →
      T < W * (u T a * u T i * u T j * u T k))) (g : i ≤ j) (f : j ≤ k) :=
    isolated u hu hw hh g f
  rcases le_total b c with bc|cb
  · rcases le_total c d with cd|dc
    · exact h' h bc cd
    rcases le_total b d with bd|db
    · apply h' _ bd dc
      simpa only [or_comm,or_assoc,or_left_comm,mul_comm,mul_assoc,mul_left_comm] using h
    · apply h' _ db bc
      simpa only [or_comm,or_assoc,or_left_comm,mul_comm,mul_assoc,mul_left_comm] using h
  · rcases le_total b d with bd|db
    · apply h' _ cb bd
      simpa only [or_comm,or_assoc,or_left_comm,mul_comm,mul_assoc,mul_left_comm] using h
    rcases le_total c d with cd|dc
    · apply h' _ cd db
      simpa only [or_comm,or_assoc,or_left_comm,mul_comm,mul_assoc,mul_left_comm] using h
    · apply h' _ dc cb
      simpa only [or_comm,or_assoc,or_left_comm,mul_comm,mul_assoc,mul_left_comm] using h


private lemma frontEvery {W a b c d : ℕ}
    (u : ℕ → ℕ → ℕ) (hu : ∀ T x, u T x = if T ≤ x then 1 else x) (hw : 1 ≤ W)
    (h : (∀ T : ℕ, T ≤ a ∨ T ≤ b ∨ T ≤ c ∨ T ≤ d →
      T < W * (u T a * u T b * u T c * u T d))) :
    a < W^8 ∧ b < W^8 ∧ c < W^8 ∧ d < W^8 := by
  refine ⟨frontOne u hu hw h,frontOne (b:=a) (c:=c) (d:=d) u hu hw ?_,
    frontOne (b:=a) (c:=b) (d:=d) u hu hw ?_, frontOne (b:=a) (c:=b) (d:=c) u hu hw ?_⟩
  all_goals simpa only [or_comm,or_assoc,or_left_comm,mul_comm,mul_assoc,mul_left_comm] using h

private lemma obstacle (k : ℕ) (h : 1024 ≤ k) : (2^144 * (k+1)^4)^8 ≤ 3^k := by
  induction k,h using Nat.le_induction with
  | base => decide +kernel
  | succ k h ih =>
    have H : (k+2)^32 ≤ 3*(k+1)^32 := by
      apply le_of_mul_le_mul_left _ (show 0 < (1025:ℕ)^32 by positivity)
      calc
        _ = (1025*(k+2))^32 := (mul_pow _ _ _).symm
        _ ≤ (1026*(k+1))^32 := Nat.pow_le_pow_left (by omega) _
        _ = 1026^32*(k+1)^32 := mul_pow _ _ _
        _ ≤ (1025^32*3)*(k+1)^32 := Nat.mul_le_mul_right _ (by decide +kernel)
        _ = _ := mul_assoc _ _ _
    rw [mul_pow,← pow_mul (k+1) 4 8] at ih
    rw [mul_pow,← pow_mul (k+1+1) 4 8,pow_succ 3]
    refine (Nat.mul_le_mul_left ((2^144)^8) H).trans ?_
    rw [mul_comm 3, ← mul_assoc]
    exact Nat.mul_le_mul_right 3 ih


private theorem bound {p q r k e f g : ℕ} (h3 : 3 ≤ p) (h4 : 3 ≤ q) (h5 : 3 ≤ r)
    (hp : p ≤ 7) (hq : q ≤ 31) (hr : r < 10^18)
    (scale :
      let Q := fun x u t : ℕ => (u+1)*(if t ≤ x^u then x^2 else max (x^2) (x^u))
      ∀ t : ℕ, t ≤ 3^k ∨ t ≤ p^e ∨ t ≤ q^f ∨ t ≤ r^g →
        t ≤ 4*(Q 3 k t*Q p e t*Q q f t*Q r g t)) :
    k ≤ 1024 ∧ e ≤ 1024 ∧ f ≤ 1024 ∧ g ≤ 1024 := by
  let n := max (max k e) (max f g)
  let u := n+1
  have hi : k+1 ≤ u := by unfold u n; omega
  have hj : e+1 ≤ u := by unfold u n; omega
  have hk : f+1 ≤ u := by unfold u n; omega
  have hl : g+1 ≤ u := by unfold u n; omega
  have pos : 0 < u := Nat.succ_pos n
  let trail := fun T x : ℕ => if T ≤ x then 1 else x
  have z : ∀ T : ℕ, T ≤ 3^k ∨ T ≤ p^e ∨ T ≤ q^f ∨ T ≤ r^g →
      T < (2^144*u^4) * (trail T (3^k) * trail T (p^e) * trail T (q^f) * trail T (r^g)) := by
    intro T hc
    have point (x h : ℕ) (hx : 3 ≤ x) (s : h+1 ≤ u) (v : ℕ) (hv : x ≤ v) :
        (h+1)*(if T ≤ x^h then x^2 else max (x^2) (x^h)) ≤ u*v^2*trail T (x^h) := by
      unfold trail
      split
      · rw [mul_one]
        exact Nat.mul_le_mul s (Nat.pow_le_pow_left hv _)
      rw [mul_assoc u]
      exact Nat.mul_le_mul s (max_le
        ((Nat.pow_le_pow_left hv 2).trans (Nat.le_mul_of_pos_right _
          (Nat.pow_pos (by omega : 0 < x))))
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < v))))
    have F := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (point 3 k le_rfl hi 3 le_rfl)
        (point p e h3 hj 7 hp)) (point q f h4 hk 31 hq)) (point r g h5 hl (10^18) hr.le))
    refine ((scale T hc).trans F).trans_lt ?_
    have tr {x y : ℕ} (hx : 3 ≤ x) : 0 < trail T (x^y) := by
      unfold trail
      split
      · exact Nat.zero_lt_one
      · exact Nat.pow_pos (by omega)
    let w := trail T (3^k) * trail T (p^e) * trail T (q^f) * trail T (r^g)
    have hZ : 0 < w := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (tr le_rfl) (tr h3))
      (tr h4)) (tr h5)
    have a := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (show (4*(3*7*31*(10^18))^2:ℕ) < 2^144 by decide)
        (show 0 < u^4 by positivity)) hZ
    refine lt_of_eq_of_lt ?_ a
    unfold w
    ring
  obtain ⟨a,b,c,d⟩ := frontEvery trail (fun _ _ => rfl) (show 0 < 2^144*u^4 by positivity) z
  have x : 3^n < (2^144*(n+1)^4)^8 := by
    have H {x y W : ℕ} (hx : 3 ≤ x) (h : x^y < W) (hm : n ≤ y) : 3^n < W :=
      ((Nat.pow_le_pow_right (by decide : 0 < 3) hm).trans
        (Nat.pow_le_pow_left hx _)).trans_lt h
    rcases show n ≤ k ∨ n ≤ e ∨ n ≤ f ∨ n ≤ g by unfold n; omega with h|h|h|h
    · exact H le_rfl a h
    · exact H h3 b h
    · exact H h4 c h
    · exact H h5 d h
  have y : n < 1024 := lt_of_not_ge (fun h => not_lt_of_ge (obstacle n h) x)
  unfold n at y
  omega

private lemma sigId (r n : ℕ) (hr : 3 ≤ r) :
    (r-1)*(∑ j ∈ range n, r^j)+1=r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,pow_succ]
    have h := Nat.sub_add_cancel (show 1 ≤ r by omega)
    nlinarith only [ih,congrArg (fun x => x*r^n) h]

private lemma momId (r n : ℕ) (hr : 3 ≤ r) :
    (r-1)*(∑ j ∈ range n, r^j*(j+1))+(∑ j ∈ range n, r^j)=n*r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,pow_succ]
    have h := Nat.sub_add_cancel (show 1 ≤ r by omega)
    nlinarith only [ih,congrArg (fun x => x*(n+1)*r^n) h]

private lemma sigPos (r n : ℕ) (hn : 0 < n) : 0 < ∑ j ∈ range n, r^j := by
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨0,Finset.mem_range.mpr hn,by simp⟩

private theorem recover {r g X Y Z : ℕ} (hr : 3 ≤ r) (hg : 0 < g) (hy : 0 < Y)
    (he : X*(∑ j ∈ range (g+1), r^j*(j+1)) + Y*(∑ j ∈ range (g+1), r^j) =
      2*(Z*((g+1)*r^g))) :
    let T := (g+1)*(2*Z-X)-Y
    0 < T ∧ (g*X+Y+T-1)/T=r := by
  let A := ∑ j ∈ range g, r^j*(j+1)
  let B := ∑ j ∈ range g, r^j
  let T := (g+1)*(2*Z-X)-Y
  have m : 0 < r^g := Nat.pow_pos (by omega)
  have sig : (r-1)*B+1=r^g := sigId r g hr
  have mom : (r-1)*A+B=g*r^g := momId r g hr
  have bp : 0 < B := sigPos r g hg
  rw [sum_range_succ,sum_range_succ] at he
  change X*(A+r^g*(g+1)) + Y*(B+r^g) = 2*(Z*((g+1)*r^g)) at he
  have t1 : (g+1)*X+Y < (g+1)*(2*Z) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r^g))
    nlinarith only [he,Nat.zero_le (X*A),Nat.mul_pos hy bp]
  have xz : X < 2*Z := lt_of_mul_lt_mul_left
    ((Nat.le_add_right _ Y).trans_lt t1) (Nat.zero_le _)
  have t2 : Y < (g+1)*(2*Z-X) := by
    rw [Nat.mul_sub]
    omega
  have tp : 0 < T := Nat.sub_pos_of_lt t2
  have et : T*r^g=X*A+Y*B := by
    have a := congrArg (fun z => r^g*(g+1)*z) (Nat.sub_add_cancel xz.le)
    have b := congrArg (fun z => r^g*z) (Nat.sub_add_cancel t2.le)
    unfold T
    nlinarith only [a,b,he]
  have h0 : (r-1)+1=r := Nat.sub_add_cancel (by omega)
  have hi : g*X+Y ≤ r*T := by
    have v : B ≤ A := Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have i1 : g*r^g ≤ r*A := by
      nlinarith only [mom,v,congrArg (fun z => z*A) h0]
    have i2 : r^g ≤ r*B := by
      nlinarith only [sig,bp,congrArg (fun z => z*B) h0]
    apply le_of_mul_le_mul_right _ m
    rw [mul_assoc r,et]
    nlinarith only [Nat.mul_le_mul_left X i1,Nat.mul_le_mul_left Y i2]
  have lo : (r-1)*T < g*X+Y := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r^g))
    rw [mul_assoc (r-1),et]
    nlinarith only [congrArg (fun z => z*X) mom,congrArg (fun z => z*Y) sig,
      Nat.zero_le (X*B),hy]
  refine ⟨tp,?_⟩
  change (g*X+Y+T-1)/T=r
  apply Nat.div_eq_of_lt_le
  · nlinarith only [lo,Nat.sub_add_cancel (show 1 ≤ g*X+Y+T by omega),
      congrArg (fun z => z*T) h0]
  · nlinarith only [hi,Nat.sub_add_cancel (show 1 ≤ g*X+Y+T by omega)]

private theorem divide {r g X Y Z : ℕ} (hr : 3 ≤ r)
    (he : X*(∑ j ∈ range (g+1), r^j*(j+1)) + Y*(∑ j ∈ range (g+1), r^j) =
      2*(Z*((g+1)*r^g))) :
    let H : ℤ := X - ((r:ℤ)-1)*Y
    let K : ℤ := 2*(Z:ℤ)-r*(2*(Z:ℤ)-X)
    ((r:ℤ)^g ∣ H) ∧ (H ∣ (r:ℤ)^g*(g+1:ℕ)*K) := by
  let A := ∑ j ∈ range (g+1), r^j*(j+1)
  let B := ∑ j ∈ range (g+1), r^j
  let H : ℤ := X - ((r:ℤ)-1)*Y
  let K : ℤ := 2*(Z:ℤ)-r*(2*(Z:ℤ)-X)
  change X*A + Y*B = 2*(Z*((g+1)*r^g)) at he
  have u : (r-1)*B+1=r^(g+1) := sigId r _ hr
  have v : (r-1)*A+B=(g+1)*r^(g+1) := momId r _ hr
  have w : 1 ≤ r := by omega
  rw [pow_succ] at u v
  zify [w] at u v he
  have e : H*B = (r:ℤ)^g*(g+1:ℕ)*K := by
    unfold H K
    push_cast
    linear_combination (X:ℤ)*v - ((r:ℤ)-1)*he
  have h : H = (r:ℤ)^g*((r:ℤ)*H-((r:ℤ)-1)*(g+1:ℕ)*K) := by
    linear_combination H*u - ((r:ℤ)-1)*e
  exact ⟨⟨_,h⟩,⟨_,e.symm⟩⟩

/-- Uniform scale bound, for any four distinct odd primes. -/
def H1 : Prop :=
  ∀ a p q r k e f g : ℕ, a.Prime → p.Prime → q.Prime → r.Prime →
    3 ≤ a → a < p → p < q → q < r → 0 < k → 0 < e → 0 < f → 0 < g →
    let A := fun x u : ℕ => ∑ j ∈ range (u+1), x^j*(j+1)
    let B := fun x u : ℕ => ∑ j ∈ range (u+1), x^j
    let P := fun x u : ℕ => (u+1)*x^u
    let Q := fun x u t : ℕ => (u+1)*(if t ≤ x^u then x^2 else max (x^2) (x^u))
    A a k*A p e*A q f*A r g + B a k*B p e*B q f*B r g =
      2*(P a k*P p e*P q f*P r g) →
    ∀ t : ℕ, t ≤ a^k ∨ t ≤ p^e ∨ t ≤ q^f ∨ t ≤ r^g →
      t ≤ 4*(Q a k t*Q p e t*Q q f t*Q r g t)

/-- A finite three-block calculation. The last prime is reconstructed. -/
def H2 : Prop :=
  ∀ p ∈ ({5,7} : Finset ℕ), ∀ q ∈ Icc (p+1) 31, q.Prime →
    ∀ k ∈ Icc 2 1024, ∀ e ∈ Icc 1 1024, ∀ f ∈ Icc 1 1024, ∀ g ∈ Icc 1 1024,
    let A := fun x u : ℕ => ∑ j ∈ range (u+1), x^j*(j+1)
    let B := fun x u : ℕ => ∑ j ∈ range (u+1), x^j
    let P := fun x u : ℕ => (u+1)*x^u
    let Q := fun x u t : ℕ => (u+1)*(if t ≤ x^u then x^2 else max (x^2) (x^u))
    let X := A 3 k*A p e*A q f
    let Y := B 3 k*B p e*B q f
    let Z := P 3 k*P p e*P q f
    let T := (g+1)*(2*Z-X)-Y
    let r := (g*X+Y+T-1)/T
    let H : ℤ := X - ((r:ℤ)-1)*Y
    let K : ℤ := 2*(Z:ℤ)-r*(2*(Z:ℤ)-X)
    0 < T → q < r → r < 10^18 → r.Prime →
    4*(p-1)*(q-1)*(r-1) < 3*p*q*r →
    (∀ t ∈ ({3^k,p^e,q^f,r^g} : Finset ℕ), t ≤ 4*(Q 3 k t*Q p e t*Q q f t*Q r g t)) →
    ((r:ℤ)^g ∣ H) → ¬(H ∣ (r:ℤ)^g*(g+1:ℕ)*K)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp q hq r hr hqp hrp k e f g hk he hf hg _ _ _ hφ heq
  have hpp : p.Prime := by
    have hd : p = 5 ∨ p = 7 := by simpa using hp
    rcases hd with rfl|rfl <;> decide
  have pp : p = 5 ∨ p = 7 := by simpa using hp
  have h3p : 3 < p := by omega
  obtain ⟨hpq,hq1⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hqr,hr1⟩ := Finset.mem_Icc.mp hr
  have h10 : r < 10^18 := by omega
  have raw := necessary_raw hpp hqp hrp h3p hpq hqr heq
  have scale := h1 3 p q r k e f g (by decide) hpp hqp hrp le_rfl h3p hpq hqr
    (by omega) he hf hg raw
  obtain ⟨kb,eb,fb,gb⟩ := bound (p:=p) (q:=q) (r:=r) (k:=k) (e:=e) (f:=f) (g:=g)
    h3p.le (by omega) (by omega) (by omega) hq1 h10 scale
  have E := euler hpp hqp hrp h3p hpq hqr (by omega) he hf hg hφ
  let A := fun x u : ℕ => ∑ j ∈ range (u+1), x^j*(j+1)
  let B := fun x u : ℕ => ∑ j ∈ range (u+1), x^j
  let P := fun x u : ℕ => (u+1)*x^u
  let X := A 3 k*A p e*A q f
  let Y := B 3 k*B p e*B q f
  let Z := P 3 k*P p e*P q f
  let T := (g+1)*(2*Z-X)-Y
  have hy : 0 < Y := Nat.mul_pos (Nat.mul_pos (sigPos 3 _ (Nat.succ_pos k))
    (sigPos p _ (Nat.succ_pos e))) (sigPos q _ (Nat.succ_pos f))
  have eqn : X*A r g+Y*B r g = 2*(Z*((g+1)*r^g)) := raw
  have R : 3 ≤ r := by omega
  have recov : 0 < T ∧ (g*X+Y+T-1)/T=r :=
    recover (X:=X) (Z:=Z) R hg hy eqn
  have dv := divide (X:=X) (Y:=Y) (Z:=Z) (g:=g) R eqn
  have check := h2 p hp q hq hqp (k) (Finset.mem_Icc.mpr ⟨hk,kb⟩)
    e (Finset.mem_Icc.mpr ⟨he,eb⟩) f (Finset.mem_Icc.mpr ⟨hf,fb⟩)
    g (Finset.mem_Icc.mpr ⟨hg,gb⟩)
  dsimp only at check
  rw [recov.2] at check
  apply check recov.1 hqr h10 hrp E _ dv.1 dv.2
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  exact scale t (by rcases ht with h|h|h|h <;> omega)

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
