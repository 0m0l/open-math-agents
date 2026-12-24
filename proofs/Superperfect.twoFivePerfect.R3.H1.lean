import OMAReductions.R_Superperfect_twoFivePerfect_R3
import Mathlib
/-!
# The second divisor sum at multiplier five

A joint finite bound by Codex d6d80914 and Codex 4e1cd5b1.
Branch on the exact exponent of a forced prime on one side of the two
divisor-sum identities. The search chooses primes by gcd and verifies
their primality separately with Lucas certificates.
-/
namespace Chain5
open ArithmeticFunction

def L : ℕ := 2^64

def inner (f : ℕ → Bool) (p bound c r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, x =>
    if bound < x ∨ r < c*x then true
    else f x && inner f p bound c r n (x*p)

def check (pick : ℕ → ℕ) (m : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n+1, a,b,s,t =>
    let u := t / Nat.gcd t (m*a)
    let v := s / Nat.gcd s b
    if L < a*u ∨ m*L < b*v then true
    else if Nat.gcd (2*a) u != 1 || Nat.gcd (2*b) v != 1 then true
    else if m == 5 && a == 3 && b == 8 then true
    else
      let left := v == 1 || (u != 1 && decide (b*v ≤ m*a*u))
      let w := if left then u else v
      let p := pick w
      let f := fun x =>
        let q := (p*x-1)/(p-1)
        if left then check pick m n (a*x) b (s*q) t
        else check pick m n a (b*x) s (t*q)
      w % p == 0 &&
        inner f p (if left then L/a else m*L/b) (s*t*p-m*a*b*(p-1)) (s*t) 69 p

def both (pick : ℕ → ℕ) (i j : ℕ) :=
  if i+j == 0 then true else
    check pick 5 35 (2^i) (2^j) (2^(i+1)-1) (2^(j+1)-1)

def odd (pick : ℕ → ℕ) (m p : ℕ) (left : Bool) :=
  let f := fun x =>
    let q := (p*x-1)/(p-1)
    if left then check pick m 35 x 1 q 1
    else check pick m 35 1 x 1 q
  inner f p (m*L) 0 0 69 p

def loop (f : ℕ → Bool) : ℕ → Bool
 | 0 => true
 | n+1 => f n && loop f n

def row (pick : ℕ → ℕ) (i : ℕ) :=
  loop (both pick i) 67

def odds (pick : ℕ → ℕ) :=
  [2,5].all fun m => [3,5,7,11,13,17,19].all fun p =>
    odd pick m p true && odd pick m p false

def W (m k y a b : ℕ) : Prop :=
  0 < k ∧ k ≤ L ∧ 0 < y ∧ y ≤ m*L ∧ sigma 1 k = y ∧ sigma 1 y = m*k ∧
  ∃ x z : ℕ, Odd x ∧ Odd z ∧ a.Coprime x ∧ b.Coprime z ∧ k=a*x ∧ y=b*z
lemma scanAt {f : ℕ → Bool} {p bound c r n i j : ℕ} (hp : 0 < p) (hij : i ≤ j)
    (hb : p^j ≤ bound) (hc : c*p^j ≤ r)
    (hs : inner f p bound c r n (p^i) = true) : f (p^j) = true := by
  induction n generalizing i with
  | zero => simp [inner] at hs
  | succ n ih =>
    have h := Nat.pow_le_pow_right hp hij
    rw [inner, if_neg (not_or.mpr ⟨not_lt.mpr (h.trans hb),
      not_lt.mpr ((Nat.mul_le_mul_left c h).trans hc)⟩), Bool.and_eq_true] at hs
    rcases hij.eq_or_lt with he|hl
    · exact he ▸ hs.1
    exact ih (i:=i+1) hl (by rw [pow_succ];exact hs.2)

lemma startAt {f : ℕ → Bool} {p bound c r j : ℕ} (hp : 0 < p) (hj : 1 ≤ j)
    (hb : p^j ≤ bound) (hc : c*p^j ≤ r)
    (hs : inner f p bound c r 69 p = true) : f (p^j) = true :=
  scanAt hp hj hb hc (n:=69) (by rwa [pow_one])

lemma sigma_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p^e) = (p*p^e-1)/(p-1) := by
  rw [sigma_one_apply_prime_pow hp,Nat.geomSum_eq hp.two_le,pow_succ']

lemma powerCost {p r s e : ℕ} (hp : p.Prime)
    (h : r * sigma 1 (p^e) ≤ s * p^e) :
    (r*p - s*(p-1))*p^e ≤ r := by
  have ht : p-1+1=p := Nat.sub_add_cancel hp.pos
  have he : sigma 1 (p^e) * (p-1) + 1 = p*p^e := by
    rw [sigma_one_apply_prime_pow hp]
    have h0 := geom_sum_mul_add (p-1) (e+1)
    rw [ht, pow_succ' p] at h0
    simpa using h0
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add, mul_assoc, ← he, mul_add, mul_one]
  rw [add_comm]
  apply Nat.add_le_add_left
  simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_right (p-1) h

lemma extractPower {p a x : ℕ} (hp : p.Prime) (hd : p ∣ x)
    (ho : Odd x) (hax : Nat.Coprime a x) :
    ∃ e w : ℕ, 1 ≤ e ∧ x=p^e*w ∧ Odd w ∧ Nat.Coprime a (p^e) ∧ Nat.Coprime (a*p^e) w := by
  obtain ⟨e,w,hn,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by obtain ⟨i,hi⟩:=ho;omega : x ≠ 0) p hp.ne_one
  subst x
  have hw : w ∣ p^e*w := dvd_mul_left _ _
  refine ⟨e,w,?_,rfl,(Nat.odd_mul.mp ho).2,hax.of_dvd_right (dvd_mul_right _ _),
    (hax.of_dvd_right hw).mul_left ((hp.coprime_iff_not_dvd.mpr hn).pow_left e)⟩
  by_contra! h
  have : e=0 := by omega
  simp [this,hn] at hd

lemma getbound {u v w B : ℕ} (hq : 0 < u) (hw : Odd w) (h : u*v*w ≤ B) :
    v ≤ B/u := by
  apply (Nat.le_div_iff_mul_le hq).mpr
  rw [mul_comm]
  exact (Nat.le_mul_of_pos_right _ (by obtain ⟨i,hi⟩:=hw;omega : 0 < w)).trans h


section
variable (lowW : ∀ {m k y a b : ℕ}, W m k y a b → sigma 1 a * sigma 1 b ≤ m*a*b)
include lowW

lemma leftEx {m k y a b p x z : ℕ} (h : W m k y a b)
    (hx : Odd x) (hz : Odd z) (hc : Nat.Coprime a x) (hc' : Nat.Coprime b z)
    (hk : k=a*x) (hy : y=b*z) (hp : p.Prime) (hd : p ∣ x) :
    ∃ e : ℕ, 1 ≤ e ∧ W m k y (a*p^e) b ∧ p^e ≤ L/a ∧
    (sigma 1 a * sigma 1 b * p-m*a*b*(p-1))*p^e ≤ sigma 1 a * sigma 1 b ∧
    sigma 1 (a*p^e) = sigma 1 a * ((p*p^e-1)/(p-1)) := by
  obtain ⟨e,w,he,hw,how,hap,hcw⟩ := extractPower hp hd hx hc
  rw [hw,← mul_assoc] at hk
  have hn : W m k y (a*p^e) b :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1, w,z,how,hz,hcw,hc',hk,hy⟩
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h0;rw [h0,zero_mul,zero_mul] at hk;exact h.1.ne' hk)
  have heq : sigma 1 (a*p^e) = sigma 1 a * sigma 1 (p^e) :=
    isMultiplicative_sigma.map_mul_of_coprime hap
  refine ⟨e,he,hn,getbound ha how (hk ▸ h.2.1),powerCost hp ?_,by rw [heq,sigma_pow hp]⟩
  have hl := lowW hn
  rw [heq] at hl
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hl

lemma rightEx {m k y a b p x z : ℕ} (h : W m k y a b)
    (hx : Odd x) (hz : Odd z) (hc : Nat.Coprime a x) (hc' : Nat.Coprime b z)
    (hk : k=a*x) (hy : y=b*z) (hp : p.Prime) (hd : p ∣ z) :
    ∃ e : ℕ, 1 ≤ e ∧ W m k y a (b*p^e) ∧ p^e ≤ m*L/b ∧
    (sigma 1 a * sigma 1 b * p-m*a*b*(p-1))*p^e ≤ sigma 1 a * sigma 1 b ∧
    sigma 1 (b*p^e) = sigma 1 b * ((p*p^e-1)/(p-1)) := by
  obtain ⟨e,w,he,hw,how,hbp,hcw⟩ := extractPower hp hd hz hc'
  rw [hw,← mul_assoc] at hy
  have hn : W m k y a (b*p^e) :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1, x,w,hx,how,hc,hcw,hk,hy⟩
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h0;rw [h0,zero_mul,zero_mul] at hy;exact h.2.2.1.ne' hy)
  have heq : sigma 1 (b*p^e) = sigma 1 b * sigma 1 (p^e) :=
    isMultiplicative_sigma.map_mul_of_coprime hbp
  refine ⟨e,he,hn,getbound hb how (hy ▸ h.2.2.2.1),powerCost hp ?_,by rw [heq,sigma_pow hp]⟩
  have hl := lowW hn
  rw [heq] at hl
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hl

variable (forceW : ∀ {m k y a b : ℕ}, W m k y a b → ∀ x z, Odd x → Odd z →
    Nat.Coprime a x → Nat.Coprime b z → k=a*x → y=b*z →
    (sigma 1 b / Nat.gcd (sigma 1 b) (m*a)) ∣ x ∧ (sigma 1 a / Nat.gcd (sigma 1 a) b) ∣ z)
include forceW

lemma sound (g : ℕ → ℕ) (hg : ∀ w, (g w).Prime) (m k y n a b : ℕ)
    (h : W m k y a b) (ht : check g m n a b (sigma 1 a) (sigma 1 b) = true) :
    m = 5 ∧ W m k y 3 8 := by
  induction n generalizing a b with
  | zero => simp [check] at ht
  | succ n ih =>
    obtain ⟨x,z,hx,hz,hc,hc',hk,hy⟩ := h.2.2.2.2.2.2
    obtain ⟨hu,hv⟩ := forceW h x z hx hz hc hc' hk hy
    let u := sigma 1 b / Nat.gcd (sigma 1 b) (m*a)
    let v := sigma 1 a / Nat.gcd (sigma 1 a) b
    change u ∣ x at hu
    change v ∣ z at hv
    have ux := Nat.le_of_dvd (by obtain ⟨i,hi⟩ := hx;omega : 0<x) hu
    have vz := Nat.le_of_dvd (by obtain ⟨i,hi⟩ := hz;omega : 0<z) hv
    have ub : a*u ≤ L := (Nat.mul_le_mul_left a ux).trans (hk ▸ h.2.1)
    have vb : b*v ≤ m*L := (Nat.mul_le_mul_left b vz).trans (hy ▸ h.2.2.2.1)
    have gu := (((Nat.coprime_two_left.mpr hx).mul_left hc).of_dvd_right hu).gcd_eq_one
    have gv := (((Nat.coprime_two_left.mpr hz).mul_left hc').of_dvd_right hv).gcd_eq_one
    rw [check] at ht
    dsimp only at ht
    have hfalse : ¬ (L < a*u ∨ m*L < b*v) := not_or.mpr ⟨ub.not_gt,vb.not_gt⟩
    simp only [u,v] at gu gv hfalse
    simp only [hfalse,↓reduceIte,gu,gv,bne_self_eq_false,Bool.false_or,Bool.false_eq_true] at ht
    split at ht
    · rename_i hcase
      simp only [Bool.and_eq_true,beq_iff_eq] at hcase
      obtain ⟨⟨hm,rfl⟩,rfl⟩ := hcase
      exact ⟨hm,h⟩
    rename_i hnot
    split at ht
    · simp only [Bool.and_eq_true,beq_iff_eq] at ht
      have hp := hg u
      have hd : g u ∣ x := (Nat.dvd_of_mod_eq_zero ht.1).trans hu
      obtain ⟨e,he,hn,hb,hcost,heq⟩ := leftEx lowW h hx hz hc hc' hk hy hp hd
      apply ih _ _ hn
      rw [heq]
      exact startAt hp.pos he hb hcost ht.2
    · simp only [Bool.and_eq_true,beq_iff_eq] at ht
      have hp := hg v
      have hd : g v ∣ z := (Nat.dvd_of_mod_eq_zero ht.1).trans hv
      obtain ⟨e,he,hn,hb,hcost,heq⟩ := rightEx lowW h hx hz hc hc' hk hy hp hd
      apply ih _ _ hn
      rw [heq]
      exact startAt hp.pos he hb hcost ht.2

end
end Chain5
namespace Bound106
open ArithmeticFunction

lemma residual {k y x z : ℕ} (hk : k=3*x) (hy : y=8*z) (ho : Odd z)
    (hc : Nat.Coprime 3 x) (hs : sigma 1 k = y) (ht : sigma 1 y = 5*k) :
    sigma 1 z = x ∧ sigma 1 x = 2*z := by
  have hc8 : Nat.Coprime 8 z := (Nat.coprime_two_left.mpr ho).pow_left 3
  have h3 : sigma 1 3 = 4 := by
    simpa [Finset.sum_range_succ] using
      (sigma_one_apply_prime_pow (i:=1) (show Nat.Prime 3 by decide))
  have h8 : sigma 1 8 = 15 := by
    convert sigma_one_apply_prime_pow (i:=3) Nat.prime_two using 1
    all_goals norm_num [Finset.sum_range_succ]
  rw [hk,hy,isMultiplicative_sigma.map_mul_of_coprime hc,h3] at hs
  rw [hy,hk,isMultiplicative_sigma.map_mul_of_coprime hc8,h8] at ht
  omega

private lemma ratio {p : ℕ} (hp : p.Prime) (hl : 23 ≤ p) (e : ℕ) :
    sigma 1 (p^e) * 22 ≤ p^e * 23 := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ,Nat.add_mul]
    have h := Nat.mul_le_mul_left (p^e) hl
    rw [← pow_succ] at h
    omega

private lemma pack (n : ℕ) (hn : 0 < n) (h : ∀ p : ℕ, p.Prime → p ∣ n → 23 ≤ p)
    (h4 : ¬4 ∣ sigma 1 n) :
    ∃ w : ℕ, sigma 1 n * 22^w ≤ n * 23^w ∧
      23^(2*w) ≤ n*23 ∧ (¬2 ∣ sigma 1 n → 23^(2*w) ≤ n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    cases e with
    | zero => exact ⟨0,by simp,by simp,by simp⟩
    | succ e =>
      have hl := h p hp (dvd_pow_self p (Nat.succ_ne_zero e))
      have h1 : p ≤ p^(e+1) := by
        simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e+1 by omega)
      refine ⟨1,by simpa using ratio hp hl (e+1),by norm_num; omega,?_⟩
      intro hx
      cases e with
      | zero =>
        rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ,Finset.sum_range_succ] at hx
        have hodd := hp.odd_of_ne_two (by omega)
        simp only [Finset.range_zero,Finset.sum_empty,pow_zero,pow_one] at hx
        obtain ⟨k,hk⟩ := hodd
        omega
      | succ e =>
        exact (Nat.pow_le_pow_left hl 2).trans (Nat.pow_le_pow_right hp.pos (by omega))
  | coprime a b ha hb hc ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc] at h4 ⊢
    obtain ⟨u,hu,hu',huo⟩ := ia (by omega)
      (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b))
      (fun hd => h4 (dvd_mul_of_dvd_left hd _))
    obtain ⟨v,hv,hv',hvo⟩ := ib (by omega)
      (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))
      (fun hd => h4 (dvd_mul_of_dvd_right hd _))
    refine ⟨u+v,?_,?_,?_⟩
    · rw [pow_add,pow_add,mul_mul_mul_comm (sigma 1 a),mul_mul_mul_comm a]
      exact Nat.mul_le_mul hu hv
    · rw [mul_add,pow_add]
      by_cases h2 : 2 ∣ sigma 1 a
      · have hb2 : ¬2 ∣ sigma 1 b := fun he => h4 (Nat.mul_dvd_mul h2 he)
        rw [mul_right_comm a b 23]
        exact Nat.mul_le_mul hu' (hvo hb2)
      · rw [mul_assoc a b 23]
        exact Nat.mul_le_mul (huo h2) hv'
    · intro he
      rw [mul_add,pow_add]
      exact Nat.mul_le_mul (huo fun hd => he (dvd_mul_of_dvd_left hd _))
        (hvo fun hd => he (dvd_mul_of_dvd_right hd _))

theorem small {m k y : ℕ} (hm : m = 2 ∨ m = 5) (hk : 0 < k)
    (hle : k ≤ 2^64) (ho : Odd k) (hy : Odd y)
    (hs : sigma 1 k = y) (ht : sigma 1 y = m*k) :
    ∃ p : ℕ, p.Prime ∧ p < 23 ∧ (p ∣ k ∨ p ∣ y) := by
  by_contra! h
  have hk2 : ¬2 ∣ sigma 1 k := hs ▸ hy.not_two_dvd_nat
  have h4 : ¬4 ∣ sigma 1 y := by
    rw [ht]
    have hko := ho.not_two_dvd_nat
    rcases hm with rfl | rfl <;> omega
  have hy0 : 0 < y := hy.pos
  have hyb : y ≤ 5*2^64 := by
    have le : y ≤ sigma 1 y := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl _,hy0.ne'⟩)
    rw [ht] at le
    exact le.trans (Nat.mul_le_mul (by omega) hle)
  obtain ⟨u,hu,_,huo⟩ := pack k hk (fun p hp hd => by
    by_contra! hlt; exact (h p hp hlt).1 hd) (by omega)
  obtain ⟨v,hv,hv',_⟩ := pack y hy0 (fun p hp hd => by
    by_contra! hlt; exact (h p hp hlt).2 hd) h4
  have hu5 : u ≤ 7 := by
    have hx := huo hk2
    by_contra! he
    have ha := Nat.pow_le_pow_right (by decide : 0 < 23) (show 16 ≤ 2*u by omega)
    omega
  have hv6 : v ≤ 7 := by
    by_contra! he
    have ha := Nat.pow_le_pow_right (by decide : 0 < 23) (show 16 ≤ 2*v by omega)
    omega
  have hsmall : 23^(u+v) < 2 * 22^(u+v) := by
    have hn : u+v ≤ 14 := by omega
    generalize u+v = n at *
    interval_cases n <;> decide
  rw [hs] at hu
  rw [ht] at hv
  have hbig : 2 * 22^(u+v) ≤ 23^(u+v) := by
    apply Nat.le_of_mul_le_mul_right _ (mul_pos hk hy0)
    calc
      _ ≤ m * 22^(u+v) * (k*y) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by omega))
      _ = y * 22^u * (m*k * 22^v) := by rw [pow_add]; ring
      _ ≤ k * 23^u * (y * 23^v) := Nat.mul_le_mul hu hv
      _ = _ := by rw [pow_add]; ring
  exact hsmall.not_ge hbig

end Bound106
namespace Chain5
open ArithmeticFunction

private lemma splitOdd (n : ℕ) (hn : 0 < n) :
    ∃ i x : ℕ, Odd x ∧ Nat.Coprime (2^i) x ∧ n = 2^i*x ∧ 2^i ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Odd n
    · exact ⟨0,n,h,by simp,by simp,by rw [pow_zero]; omega⟩
    rw [Nat.odd_iff] at h
    obtain ⟨i,x,hx,_,he,_⟩ := ih (n/2) (by omega) (by omega)
    have h2 : n = 2^(i+1)*x := by
      rw [pow_succ',mul_assoc,← he]
      omega
    exact ⟨i+1,x,hx,(Nat.coprime_two_left.mpr hx).pow_left _,h2,
      h2 ▸ Nat.le_mul_of_pos_right _ hx.pos⟩

theorem finish
    (hEven : ∀ i j : ℕ, i ≤ 64 → j ≤ 66 → 0 < i+j →
      ∀ k y, W 5 k y (2^i) (2^j) → W 5 k y 3 8)
    (hOdd : ∀ m k y, (m=2 ∨ m=5) → W m k y 1 1 → False) :
    ∀ k : ℕ, 0<k → k ≤ L → sigma 1 (sigma 1 k) ≠ 5*k := by
  intro k hk hle h
  let y := sigma 1 k
  have ht : sigma 1 y = 5*k := h
  have hy : 0 < y := sigma_pos_iff.mpr hk
  have hyl : y ≤ 5*L := by
    have le : y ≤ sigma 1 y := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl _,hy.ne'⟩)
    rw [ht] at le
    omega
  obtain ⟨i,x,hx,hcx,he,hi⟩ := splitOdd k hk
  obtain ⟨j,z,hz,hcz,hf,hj⟩ := splitOdd y hy
  have hi' : i ≤ 64 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hi.trans hle)
  have hj' : j ≤ 66 := by
    by_contra! hgt
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show 67 ≤ j by omega)
    unfold L at hyl
    omega
  have hw : W 5 k y (2^i) (2^j) :=
    ⟨hk,hle,hy,hyl,rfl,ht,x,z,hx,hz,hcx,hcz,he,hf⟩
  by_cases hn : 0 < i+j
  · obtain ⟨_,_,_,_,h1,h2,u,v,hu,hv,hcu,_,hku,hyv⟩ := hEven i j hi' hj' hn k y hw
    obtain ⟨h3,h4⟩ := Bound106.residual hku hyv hv hcu h1 h2
    exact hOdd 2 v u (Or.inl rfl) ⟨hv.pos,by omega,hu.pos,by omega,h3,h4,
      v,u,hv,hu,by simp,by simp,by simp,by simp⟩
  · have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    apply hOdd 5 k y (Or.inr rfl)
    simpa only [hi0,hj0,pow_zero] using hw

end Chain5
namespace Chain5
open ArithmeticFunction

private lemma le_sigma_self {x : ℕ} (h : 0 < x) : x ≤ sigma 1 x := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,h.ne'⟩)

theorem lower {m k y a b : ℕ} (h : W m k y a b) :
    sigma 1 a * sigma 1 b ≤ m*a*b := by
  obtain ⟨_,_,_,_,hs,ht,x,z,hx,hz,hcx,hcz,hk,hy⟩ := h
  rw [hk,hy,isMultiplicative_sigma.map_mul_of_coprime hcx] at hs
  rw [hk,hy,isMultiplicative_sigma.map_mul_of_coprime hcz] at ht
  apply Nat.le_of_mul_le_mul_right _ (mul_pos hx.pos hz.pos)
  calc
    _ ≤ sigma 1 a * sigma 1 b * (sigma 1 x * sigma 1 z) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_sigma_self hx.pos) (le_sigma_self hz.pos))
    _ = _ := by rw [mul_mul_mul_comm (sigma 1 a),hs,ht]; ring

private lemma force_gcd {a b x : ℕ} (ha : 0 < a) (h : a ∣ b*x) :
    a / Nat.gcd a b ∣ x := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_pos_of_pos_left _ ha),
    ← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (dvd_mul_right a x) h

theorem forced {m k y a b : ℕ} (h : W m k y a b) :
    ∀ x z, Odd x → Odd z → a.Coprime x → b.Coprime z → k=a*x → y=b*z →
      (sigma 1 b / Nat.gcd (sigma 1 b) (m*a)) ∣ x ∧
      (sigma 1 a / Nat.gcd (sigma 1 a) b) ∣ z := by
  intro x z _ _ hcx hcz hk hy
  obtain ⟨hk0,_,hy0,_,hs,ht,_⟩ := h
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega,zero_mul] at hk
    omega
  have hb : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega,zero_mul] at hy
    omega
  rw [hk,hy,isMultiplicative_sigma.map_mul_of_coprime hcx] at hs
  rw [hk,hy,isMultiplicative_sigma.map_mul_of_coprime hcz,← mul_assoc m a x] at ht
  exact ⟨force_gcd (sigma_pos_iff.mpr hb) ⟨_,ht.symm⟩,
    force_gcd (sigma_pos_iff.mpr ha) ⟨_,hs.symm⟩⟩

end Chain5
namespace Chain5
open ArithmeticFunction

lemma loop_true {f : ℕ → Bool} {n i : ℕ} (h : loop f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [loop,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|hl
    · exact he.symm ▸ h.1
    exact ih h.2 hl

lemma s2 (j : ℕ) : sigma 1 (2^j) = 2^(j+1)-1 := by
  rw [sigma_pow Nat.prime_two, pow_succ' 2]
  simp

theorem join (g : ℕ → ℕ) (hg : ∀ w, (g w).Prime)
    (hr : ∀ i : Fin 65, row g i.val = true)
    (ho : odds g = true) :
    ∀ k : ℕ, 0<k → k ≤ 2^64 → sigma 1 (sigma 1 k) ≠ 5*k := by
  apply finish
  · intro i j hi hj hij k y h
    have hc := loop_true (hr ⟨i,by omega⟩) (by omega : j<67)
    change both g i j = true at hc
    rw [both, if_neg (by simp only [beq_iff_eq];omega)] at hc
    refine (sound lower forced g hg 5 k y 35 _ _ h ?_).2
    rwa [s2,s2]
  intro m k y hm h
  have hs := h.2.2.2.2.1
  have ht := h.2.2.2.2.2.1
  obtain ⟨x,z,hx,hz,hcx,hcz,hkx,hyz⟩ := h.2.2.2.2.2.2
  have hko : Odd k := by simpa [hkx] using hx
  have hyo : Odd y := by simpa [hyz] using hz
  obtain ⟨p,hp,hp19,hd⟩ := Bound106.small hm h.1 h.2.1 hko hyo hs ht
  have hp2 : p ≠ 2 := by
    rintro rfl
    simp only [Nat.odd_iff] at hko hyo
    omega
  have hm' : m ∈ [2,5] := by simpa using hm
  have hp' : p ∈ [3,5,7,11,13,17,19] := by
    interval_cases p <;> first | decide | contradiction
  have hc := List.all_eq_true.mp (List.all_eq_true.mp ho _ hm') _ hp'
  rw [Bool.and_eq_true] at hc
  have no (h' : m=5 ∧ W m k y 3 8) : False := by
    obtain ⟨_,_,_,_,_,_,_,v,_,_,_,_,_,hv⟩ := h'.2
    rw [Nat.odd_iff] at hyo
    omega
  rcases hd with hd|hd
  · rw [hkx,one_mul] at hd
    obtain ⟨e,he,hn,hb,_,hσ⟩ := leftEx lower h hx hz hcx hcz hkx hyz hp hd
    have hb' : p^e ≤ m*L := (show p^e ≤ L by simpa using hb).trans
      (Nat.le_mul_of_pos_left L (by omega))
    have ht' := hc.1
    unfold odd at ht'
    dsimp only [↓reduceIte] at ht'
    have hrun := startAt hp.pos he hb' (by simp : 0*p^e ≤ 0) ht'
    apply no
    apply sound lower forced g hg m k y 35 _ _ hn
    rw [hσ]
    simpa using hrun
  · rw [hyz,one_mul] at hd
    obtain ⟨e,he,hn,hb,_,hσ⟩ := rightEx lower h hx hz hcx hcz hkx hyz hp hd
    have hb' : p^e ≤ m*L := by simpa using hb
    have ht' := hc.2
    unfold odd at ht'
    dsimp only [Bool.false_eq_true,↓reduceIte] at ht'
    have hrun := startAt hp.pos he hb' (by simp : 0*p^e ≤ 0) ht'
    apply no
    apply sound lower forced g hg m k y 35 _ _ hn
    rw [hσ]
    simpa using hrun

end Chain5


namespace Chain5
def pm (n a : ℕ) : ℕ → ℕ → ℕ
 | 0, _ => 1 % n
 | k+1, j => ((pm n a k (j/2))^2 * (if j%2 = 1 then a else 1)) % n

lemma pm_good (n a k j : ℕ) (h : j < 2 ^ k) : pm n a k j = a^j % n := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simpa using h
    simp [pm,this]
  | succ k ih =>
    rw [pow_succ] at h
    rw [pm,ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h)]
    have r : (a ^ (j/2))^2 * (if j%2=1 then a else 1) = a^j := by
      rw [← pow_mul]
      split
      · rw [← pow_succ, show j / 2 * 2 + 1 = j by omega]
      · rw [mul_one,show j / 2 * 2 = j by omega]
    conv_rhs => rw [← r]
    exact ((Nat.mod_modEq _ _).pow 2).mul_right _

def AP : List ℕ → Prop
 | [] => True
 | p::ps => Nat.Prime p ∧ AP ps

lemma AP.prime {l : List ℕ} (a : AP l) {q : ℕ} (h : q ∈ l) : q.Prime := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rw [AP] at a
    rcases List.mem_cons.mp h with rfl|h
    · exact a.1
    exact ih a.2 h

lemma pd {p : ℕ} (hp : p.Prime) (l : List ℕ) (h : p ∣ l.prod) : ∃ q ∈ l, p ∣ q := by
  induction l with
  | nil => simp at h; exact (hp.ne_one h).elim
  | cons q l ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with k|k
    · exact ⟨q,by simp,k⟩
    obtain ⟨t,ht,ht'⟩ := ih k
    exact ⟨t,List.mem_cons_of_mem _ ht,ht'⟩

def luc (n a : ℕ) (l : List ℕ) : Bool :=
  decide (1 < n ∧ n < 2^68) && l.prod == n-1 &&
    pm n a 68 (n-1) == 1 && l.all fun q => pm n a 68 ((n-1)/q) != 1

lemma certify (n a : ℕ) (l : List ℕ) (h : luc n a l = true) (hs : AP l) : Nat.Prime n := by
  simp only [luc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hn,hu⟩,hl⟩,ha⟩,hr⟩ := h
  have : NeZero n := ⟨by omega⟩
  have he (j : ℕ) (hj : j < 2^68) : pm n a 68 j = 1 ↔ (a:ZMod n)^j = 1 := by
    rw [pm_good _ _ _ _ hj, ← Nat.cast_pow]
    change a ^ j % n = 1 ↔ ((a^j:ℕ) : ZMod n) = 1
    rw [← ZMod.val_injective n |>.eq_iff, ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
  apply lucas_primality n (a:ZMod n) ((he _ (by omega : n-1 < 2^68)).mp ha)
  intro q hq hdiv
  obtain ⟨p,hp,hqp⟩ := pd hq l (by rw [hl];exact hdiv)
  have := (Nat.prime_dvd_prime_iff_eq hq (hs.prime hp)).mp hqp
  subst p
  exact mt (he _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : n-1 < 2^68))).mpr (hr q hp)

lemma branch (c : Bool) {x y : ℕ} (hx : Nat.Prime x) (hy : Nat.Prime y) :
    Nat.Prime (if c then x else y) := by split <;> assumption


set_option maxHeartbeats 0 in
def pick (w : ℕ) : ℕ := (if Nat.gcd w 7982833877568756187087050298403510936947455111203427160629153612862227688830302317316606763585915338307263282439532442287397697109665252348258393602169704963252212239958220360152984368770949877595466585898912449554310545050151406937775787393583615703224343908382513807936767147082176624798388035570782233198863505578799032500064448752544775069053050388718069509023391809249183438637490803980627738387828615796629949964751412631878890469476160418116390407273375334111561158678768461707743322359179486842139065961910775603508949665129351242730971854448723876377134663510656866668340546655977519841192138605589961237522460345953864155371057983854389404028080685907145767052810831292999389807944944457313832450907548174372211609725464681386578102120231006036803724499158378890114828918324154557568787659652703024228836264735116078376554744724386778826071868784416858586703277778762802575242612185407653613136882555249135409370614711684361357362482570244355712889888085739036719945954482951998077076952644462650230515647906707323211716240205447181530907486342115404286993344330057691258345719272573357834489868303348973807870643773385926359269920273743202707584270588893073423821705631816900188744850412396880329882724715323993525257268778754424134000013718889754427342670428091135195060792579702191413680044658870757837569205710109259000727380505714675175518011654869545787748658645141174392594716709317478020776071525093857763228078231893383910446580988841926028248116819273820267971468207236754928948467650168273138500351077123306076385861343018313003666732185981531576009483158089845177028860319632222994688227695251359085183578641345437425864658197119890649703203283818016416479929769971299518971076648370412307392367238857586827114150359902873868314320515535941183275089302185688776688216831816241331831484505909573541124701779878595180784804648012980524578106531884036588671923461010018082727786734891807961289520364482362553580918014042683429516156023933492520298657717458895852449829223995337224658952056400014265527093590341583185453096152599905522940181290020055000679807251913465509211530010311471083923075518385357595974704370720896966377871829522314805096129131776828707577422358972591249256560264399058582373910212519106119679152798304345035247234159707684310991779957541290647646284201762366628726618519551783142619950514447573121666955299365782260905898899031818411855139269870721400427264511593638895195776789732514625519117 != 1 then (if Nat.gcd w 4923791063810067643535401061063635589184980506250230218560063997182865789045005603563132556656695354039760588942342930900528747658530677829856548212063631791195320134857952101992810804097042377905826736344386737977746939764840846218870326292580465505218367454314051947213189800493272354253358947662564263661600785321813332475784720821382671753191619349052436478849927500977641541402299096758646284339023057623918745046485317764491964112089636468821813083995178991261787844139955796096587707200036413653568713361248445404025480542997004511685039356496312792976395158280961931541834525158282133456376370710657313016568675117660836282640518731084954971943644196190788085397178634786342491365890434948166135537319725839778167941500413456622320110700706131677509035678077590551022537617537965616117664048432405359973225322689439686166057241140835701162640768824235526197317916000829102527663417216285641503941382416438043504693848265215206542814374482714822411229200798977502569334027187308333722064939703007808877565448489034337763668438403195563735917283242397244897926006027458364257856380747116762988917664623853658369903754344423132952247114471637497545937461796239316153003068065517616191779414139156536189713769246620409489595327574562506937781513557984108742373082192336794882941523018313879230751432903009712257243818447917966347846197278275592128226539894279805657984409239368332274556876258207904875922264565789515104109407852897755738625744247287175564043147499536088127359220908875979294993745815641589901 != 1 then (if Nat.gcd w 13077452074628376353331255652045318253560493138341351549736834046703770826403961020927333994415592894761994456536945399291633861455769497802026799767469065438110059780709880021569411690503436339892514871560593338258278337009547986325540292918609229965704733564232465232478673086441671495667927265258631560861140336813489313382848952498746880516742011036273340913221327171895631056125750000387902267947704754786470021581043061381426879704504675750136559663931441935056434506061454672978867027539818687082392859410025578835030670253653657455513372580660164601049433850771413029201963914015748812701307853297717570148368828378928074691771304448348859713207908566877452870585009975603233674514097664007264317679876189370056599989753749558628909928471540531077426689492263399083703758087135579361508451207223825697719530596343970080439554406568351625870915966990310964348288557541219354418514404116921817019 != 1 then (if Nat.gcd w 26703965643017582745062691888623510372423905488659174940674325170967055587438819286844767655720000182925408698169877599327588893310924943607769164584202732599340476259891907523729602833203977970790101127365578164787896399091516511255270157002418362408121379545296898765135142617141929818983093387662142785522794240873488123417133087064879007166473593115845357869937632305251874951907042818953735664626742190144941066238302527439530982988913680844688122767562478859727011828621131283502731390698291928547202367347661443481 != 1 then (if Nat.gcd w 798784324717227618476558637411660311302350650077202827866052079913371340923085255854532634576621663769344476312346840915270938189981907867281749982195945329557341462060315794341103937689170904542274006167458756274743845166061451893557391723993704578935786951974043550535862432970883136682356260982982161 != 1 then (if Nat.gcd w 222719003963193325877767607512185671522189293389545712559594206029972880840840653606192026119211751130899647377741560200274925695218869368054022530552603310948538512287469617 != 1 then (if Nat.gcd w 2935489359124914762034165062593955165315086856995522192148455675080077008734809156710512579560821 != 1 then (if Nat.gcd w 712797883027760878949761816271185592367460634818231483 != 1 then (if Nat.gcd w 14102326116034468437419145269258249179 != 1 then (if Nat.gcd w 6115909044841454629 != 1 then 6115909044841454629 else 2305843009213693951) else 50544702849929377) else (if Nat.gcd w 130822312567467375572658521491 != 1 then (if Nat.gcd w 900390125669581 != 1 then 900390125669581 else 145295143558111) else 31479823396757)) else (if Nat.gcd w 1357076683265374994835659898070033680199 != 1 then (if Nat.gcd w 299300127446296128817442333 != 1 then (if Nat.gcd w 18944890940537 != 1 then 18944890940537 else 15798461357509) else 4534166740403) else (if Nat.gcd w 17452469865198648131123579 != 1 then (if Nat.gcd w 4432676798593 != 1 then 4432676798593 else 3937230404603) else 3203431780337))) else (if Nat.gcd w 4170669381124012601657582110837903679099279242799413580580920130086351999 != 1 then (if Nat.gcd w 7782130565406151493406314642501595433 != 1 then (if Nat.gcd w 4193273749854524227701337 != 1 then (if Nat.gcd w 2141993519227 != 1 then 2141993519227 else 1957650063931) else 1855860368209) else (if Nat.gcd w 1066252043089659922818713 != 1 then (if Nat.gcd w 1274564409623 != 1 then 1274564409623 else 836561914831) else 502628805631)) else (if Nat.gcd w 64456378987462395566192711702988851 != 1 then (if Nat.gcd w 194024535529239938305091 != 1 then (if Nat.gcd w 465900166691 != 1 then 465900166691 else 416450882401) else 332207361361) else (if Nat.gcd w 153436090543 != 1 then 153436090543 else 86950696619)))) else (if Nat.gcd w 15963561215684598533652236326942750229085033180705974876677583633260292633043387526734806316389882819564349809189 != 1 then (if Nat.gcd w 103609819454947646380831560609244170136924492692002293827981881 != 1 then (if Nat.gcd w 28537332858047619890941218552167 != 1 then (if Nat.gcd w 1369016555191580007667 != 1 then (if Nat.gcd w 52379047267 != 1 then 52379047267 else 26136721201) else 20845133501) else (if Nat.gcd w 277572944962506713903 != 1 then (if Nat.gcd w 17189128703 != 1 then 17189128703 else 16148168401) else 13080080081)) else (if Nat.gcd w 1756480186413985508195941766893 != 1 then (if Nat.gcd w 153924750690115997429 != 1 then (if Nat.gcd w 12936304421 != 1 then 12936304421 else 11898664849) else 11411291417) else (if Nat.gcd w 11018941331 != 1 then 11018941331 else 7960598843))) else (if Nat.gcd w 12760958060465002655847541552495239592929613069499915866363 != 1 then (if Nat.gcd w 214707092607551966038490630227 != 1 then (if Nat.gcd w 44706321809545692547 != 1 then (if Nat.gcd w 6807972547 != 1 then 6807972547 else 6566760001) else 4802611441) else (if Nat.gcd w 17166719406671482741 != 1 then (if Nat.gcd w 4189129561 != 1 then 4189129561 else 4097920381) else 3462179509)) else (if Nat.gcd w 25518575167820639862115922417 != 1 then (if Nat.gcd w 9220365292551266153 != 1 then (if Nat.gcd w 3158528101 != 1 then 3158528101 else 2919196853) else 2767631689) else (if Nat.gcd w 2664097031 != 1 then 2664097031 else 2413941289))))) else (if Nat.gcd w 165603525584069976967219104245890779728840573867412948730673546942787096069301331140218124488722278565922113728068802703901702552779193602878017485566237512719800895222243316126793891040823616434156900967 != 1 then (if Nat.gcd w 2084372607119212397764638859112092699560628117668544158895123893937138991950031933425234695229706186483514509 != 1 then (if Nat.gcd w 4996101370622990683017199280101657451480923045816218331 != 1 then (if Nat.gcd w 3638558038840604703665156257 != 1 then (if Nat.gcd w 2995126583131265147 != 1 then (if Nat.gcd w 2147483647 != 1 then 2147483647 else 1394714501) else 1214826131) else (if Nat.gcd w 1371010970384393777 != 1 then (if Nat.gcd w 1205476469 != 1 then 1205476469 else 1137318733) else 1001523179)) else (if Nat.gcd w 820601362003200024661261013 != 1 then (if Nat.gcd w 907875226897706387 != 1 then (if Nat.gcd w 989955251 != 1 then 989955251 else 917087137) else 903870199) else (if Nat.gcd w 681874036436749577 != 1 then (if Nat.gcd w 875335231 != 1 then 875335231 else 778986167) else 745603139))) else (if Nat.gcd w 33309355831276037739003989762192771035323036451589633 != 1 then (if Nat.gcd w 289534655833360188217270261 != 1 then (if Nat.gcd w 469781140064217493 != 1 then (if Nat.gcd w 715827883 != 1 then 715827883 else 656276671) else 616318177) else (if Nat.gcd w 282064776898226573 != 1 then (if Nat.gcd w 604842197 != 1 then 604842197 else 466344409) else 407865361)) else (if Nat.gcd w 37774576869769453504790243 != 1 then (if Nat.gcd w 123779733588260903 != 1 then (if Nat.gcd w 398137391 != 1 then 398137391 else 310897033) else 305175781) else (if Nat.gcd w 262209281 != 1 then 262209281 else 240813217)))) else (if Nat.gcd w 2813773460434338995577124503295423882733392306541491620744770046107384006918312747375712661 != 1 then (if Nat.gcd w 42948974011057664030227341782035671972386947302247 != 1 then (if Nat.gcd w 8167454253186398693829841 != 1 then (if Nat.gcd w 41880205436474401 != 1 then (if Nat.gcd w 208097431 != 1 then 208097431 else 201252871) else 195019441) else (if Nat.gcd w 31964668796491439 != 1 then (if Nat.gcd w 189340631 != 1 then 189340631 else 168820969) else 164511353)) else (if Nat.gcd w 3863933347944273755778017 != 1 then (if Nat.gcd w 25702522953978019 != 1 then (if Nat.gcd w 160465489 != 1 then 160465489 else 160174771) else 150332843) else (if Nat.gcd w 133338869 != 1 then 133338869 else 127159831))) else (if Nat.gcd w 1149717494806353432647686161418644342727666958869 != 1 then (if Nat.gcd w 1375815001769414147636719 != 1 then (if Nat.gcd w 13144272908601019 != 1 then (if Nat.gcd w 116085511 != 1 then 116085511 else 113229229) else 104670301) else (if Nat.gcd w 8961534763368281 != 1 then (if Nat.gcd w 95483851 != 1 then 95483851 else 93853931) else 93249971)) else (if Nat.gcd w 371337002528130525634673 != 1 then (if Nat.gcd w 5983513968326413 != 1 then (if Nat.gcd w 88009573 != 1 then 88009573 else 67987081) else 62060021) else (if Nat.gcd w 51245141 != 1 then 51245141 else 48037081)))))) else (if Nat.gcd w 9981824317052155167450424469273501470713367979563489309549370662638649898137168631538586752554662741250440409961653505150207659950504865670873128587982516443075873805628567777953657119053490495242731754645688980227607741920374106514818666007882086156258069692630812727180718779898906734377924890413295502237981746112868115053 != 1 then (if Nat.gcd w 171722683499131809165650544689611507259725539927266639502872775775319812741343076498517561006666441022547439456064481072232928708292103894044232637771855521719410007614209 != 1 then (if Nat.gcd w 1478296981472375721895358201672557332777141834260240112778316026465017411048528833718548341 != 1 then (if Nat.gcd w 4434434736675322827868900594853808528180552023 != 1 then (if Nat.gcd w 92643763685515882085459 != 1 then (if Nat.gcd w 2132921904996599 != 1 then (if Nat.gcd w 46499389 != 1 then 46499389 else 45869891) else 43435141) else (if Nat.gcd w 1465183679944477 != 1 then (if Nat.gcd w 39449441 != 1 then 39449441 else 37140797) else 32668561)) else (if Nat.gcd w 25227347224245829928537 != 1 then (if Nat.gcd w 876172828355317 != 1 then (if Nat.gcd w 29701387 != 1 then 29701387 else 29499391) else 28792661) else (if Nat.gcd w 589775951986717 != 1 then (if Nat.gcd w 25646167 != 1 then 25646167 else 22996651) else 22406023))) else (if Nat.gcd w 77622558662800144273157775104873590079312453 != 1 then (if Nat.gcd w 9588887712725267395847 != 1 then (if Nat.gcd w 470172559259047 != 1 then (if Nat.gcd w 22366891 != 1 then 22366891 else 21020917) else 20394401) else (if Nat.gcd w 412536178759049 != 1 then (if Nat.gcd w 20381027 != 1 then 20381027 else 20241187) else 19622651)) else (if Nat.gcd w 5962482328449833648387 != 1 then (if Nat.gcd w 343704150145511 != 1 then (if Nat.gcd w 19218301 != 1 then 19218301 else 17884211) else 17347717) else (if Nat.gcd w 15894979 != 1 then 15894979 else 15790321)))) else (if Nat.gcd w 1751293665845508247910938896884642406826649580868434640900034565738658818856553 != 1 then (if Nat.gcd w 9000965177340988206596918843843605526347957 != 1 then (if Nat.gcd w 3538973530018024098449 != 1 then (if Nat.gcd w 241263968822519 != 1 then (if Nat.gcd w 15778423 != 1 then 15778423 else 15290753) else 14668471) else (if Nat.gcd w 191743183492117 != 1 then (if Nat.gcd w 14199121 != 1 then 14199121 else 13503877) else 13264529)) else (if Nat.gcd w 1722612505065878083891 != 1 then (if Nat.gcd w 155100594968071 != 1 then (if Nat.gcd w 12705841 != 1 then 12705841 else 12207031) else 11106421) else (if Nat.gcd w 10746341 != 1 then 10746341 else 10510459))) else (if Nat.gcd w 936247978394706503269196510774428474647587 != 1 then (if Nat.gcd w 1115320639314078605773 != 1 then (if Nat.gcd w 107945979743743 != 1 then (if Nat.gcd w 10401361 != 1 then 10401361 else 10378063) else 10332211) else (if Nat.gcd w 91533505657199 != 1 then (if Nat.gcd w 9753949 != 1 then 9753949 else 9384251) else 9170881)) else (if Nat.gcd w 613572947881210686049 != 1 then (if Nat.gcd w 77580934464259 != 1 then (if Nat.gcd w 8901019 != 1 then 8901019 else 8715961) else 7908811) else (if Nat.gcd w 7792003 != 1 then 7792003 else 7415101))))) else (if Nat.gcd w 1976439257170638918173391049672264722648094905714099574340849032808808430063981566809291946143515120471390249590165746556115928871737178626315462377 != 1 then (if Nat.gcd w 413722935544174525054844056757524046123924055985944639089201055018397515529 != 1 then (if Nat.gcd w 82798798891062599194820617562894561985607 != 1 then (if Nat.gcd w 313198531858089822523 != 1 then (if Nat.gcd w 46743140293819 != 1 then (if Nat.gcd w 6922921 != 1 then 6922921 else 6751939) else 6700417) else (if Nat.gcd w 42002128720399 != 1 then (if Nat.gcd w 6662063 != 1 then 6662063 else 6304673) else 6294091)) else (if Nat.gcd w 179056121989755679337 != 1 then (if Nat.gcd w 33215739843437 != 1 then (if Nat.gcd w 5885051 != 1 then 5885051 else 5644087) else 5390701) else (if Nat.gcd w 5336717 != 1 then 5336717 else 5229043))) else (if Nat.gcd w 7277929338188865089853459373289070648863 != 1 then (if Nat.gcd w 108396314429027198417 != 1 then (if Nat.gcd w 24612887743711 != 1 then (if Nat.gcd w 5104249 != 1 then 5104249 else 4822039) else 4404047) else (if Nat.gcd w 17172712035961 != 1 then (if Nat.gcd w 4313591 != 1 then 4313591 else 3981071) else 3909799)) else (if Nat.gcd w 55006347017236278691 != 1 then (if Nat.gcd w 14750248651711 != 1 then (if Nat.gcd w 3883669 != 1 then 3883669 else 3798019) else 3729181) else (if Nat.gcd w 3500201 != 1 then 3500201 else 3409261)))) else (if Nat.gcd w 76830231922488225688105640200884150811098032051795814819124050353451583 != 1 then (if Nat.gcd w 889459996760985913709995118946078730889 != 1 then (if Nat.gcd w 35416444546678261387 != 1 then (if Nat.gcd w 10904342977147 != 1 then (if Nat.gcd w 3348577 != 1 then 3348577 else 3256411) else 3247921) else (if Nat.gcd w 8981580422449 != 1 then (if Nat.gcd w 3033169 != 1 then 3033169 else 2961121) else 2796203)) else (if Nat.gcd w 17250554015183344411 != 1 then (if Nat.gcd w 7011904414831 != 1 then (if Nat.gcd w 2695351 != 1 then 2695351 else 2601481) else 2460181) else (if Nat.gcd w 2384579 != 1 then 2384579 else 2099863))) else (if Nat.gcd w 31641256857052959424210918635175457347 != 1 then (if Nat.gcd w 5944584329895811351 != 1 then (if Nat.gcd w 3295869053033 != 1 then (if Nat.gcd w 1824841 != 1 then 1824841 else 1806113) else 1803647) else (if Nat.gcd w 3179082584773 != 1 then (if Nat.gcd w 1793161 != 1 then 1793161 else 1772893) else 1674289)) else (if Nat.gcd w 4301968486207617733 != 1 then (if Nat.gcd w 2672579571457 != 1 then (if Nat.gcd w 1645747 != 1 then 1645747 else 1623931) else 1609669) else (if Nat.gcd w 1395943 != 1 then 1395943 else 1307261))))))) else (if Nat.gcd w 3124207424098003525363075261089176927255882106791536610518459621010241287522333926949978995056387606723145399974135952716835718943919375728672598953638060556839742532932116240055152555828645237139640744559630400753129093014298505270549524566722047689430456275051569864223761888615894991054140113858625832086938308993389226267558834419021993062780725135271898539770019741326414320581407310752544788395571042644245985302267112439780018318867245238946625136105188406347308221160704376209206658334808430692151 != 1 then (if Nat.gcd w 2028460857577087082787590350201539852759990038932679270226931243177286760810353982787952142837362294032685884021100985487896658192445527602422965614818493946446142168893304243105553640005129463777535743629110171963956663167160779785339993493551088749799871274156043 != 1 then (if Nat.gcd w 756339464578165537011341373455033500597273317346447848780164906551984484331112752995784358199157578430348127033879599482087940239553781757 != 1 then (if Nat.gcd w 4522303288394889734067720792376450615218536818108385809534810016736151673 != 1 then (if Nat.gcd w 3079375325271829415343531250023380537 != 1 then (if Nat.gcd w 1908530709983028869 != 1 then (if Nat.gcd w 1573595606027 != 1 then (if Nat.gcd w 1270657 != 1 then 1270657 else 1238411) else 1212847) else (if Nat.gcd w 1396878241393 != 1 then (if Nat.gcd w 1193557 != 1 then 1193557 else 1170349) else 1155061)) else (if Nat.gcd w 1371254204988644479 != 1 then (if Nat.gcd w 1251894799153 != 1 then (if Nat.gcd w 1141081 != 1 then 1141081 else 1097113) else 1095343) else (if Nat.gcd w 1081627341001 != 1 then (if Nat.gcd w 1071817 != 1 then 1071817 else 1009153) else 990151))) else (if Nat.gcd w 574105346980033206999924884180434933 != 1 then (if Nat.gcd w 831818023348580699 != 1 then (if Nat.gcd w 901640133659 != 1 then (if Nat.gcd w 973001 != 1 then 973001 else 926659) else 922561) else (if Nat.gcd w 799105032619 != 1 then (if Nat.gcd w 898423 != 1 then 898423 else 889453) else 863693)) else (if Nat.gcd w 570247561969958113 != 1 then (if Nat.gcd w 715348043833 != 1 then (if Nat.gcd w 861001 != 1 then 861001 else 830833) else 797161) else (if Nat.gcd w 732541 != 1 then 732541 else 697381)))) else (if Nat.gcd w 4619715007588896188665978328061738066726852727235580885258680491 != 1 then (if Nat.gcd w 74289770296997105731546664241983161 != 1 then (if Nat.gcd w 304668890878701281 != 1 then (if Nat.gcd w 468968841833 != 1 then (if Nat.gcd w 684869 != 1 then 684869 else 684757) else 649657) else (if Nat.gcd w 406749408239 != 1 then (if Nat.gcd w 648629 != 1 then 648629 else 627091) else 599479)) else (if Nat.gcd w 195167025481835437 != 1 then (if Nat.gcd w 337933419127 != 1 then (if Nat.gcd w 583367 != 1 then 583367 else 579281) else 577531) else (if Nat.gcd w 576391 != 1 then 576391 else 552793))) else (if Nat.gcd w 23611735341903830732948230875522131 != 1 then (if Nat.gcd w 162546581577516041 != 1 then (if Nat.gcd w 302968579657 != 1 then (if Nat.gcd w 552301 != 1 then 552301 else 548557) else 536513) else (if Nat.gcd w 278245926631 != 1 then (if Nat.gcd w 530713 != 1 then 530713 else 524287) else 522061)) else (if Nat.gcd w 130291268847780241 != 1 then (if Nat.gcd w 264764223847 != 1 then (if Nat.gcd w 519499 != 1 then 519499 else 509653) else 492103) else (if Nat.gcd w 470359 != 1 then 470359 else 401201))))) else (if Nat.gcd w 673404209022777421152379730900777236128571562545395467255617023141957076009886653922194931717644125321280098600967885092856201 != 1 then (if Nat.gcd w 3872734998630897258688868036910471637753850464504108163440213703969 != 1 then (if Nat.gcd w 3109791074372364013678670458869599 != 1 then (if Nat.gcd w 60803245030446731 != 1 then (if Nat.gcd w 155905356731 != 1 then (if Nat.gcd w 398581 != 1 then 398581 else 391151) else 390001) else (if Nat.gcd w 138947781061 != 1 then (if Nat.gcd w 377011 != 1 then 377011 else 368551) else 368089)) else (if Nat.gcd w 45396713546701579 != 1 then (if Nat.gcd w 128686069849 != 1 then (if Nat.gcd w 363889 != 1 then 363889 else 353641) else 352771) else (if Nat.gcd w 93734032649 != 1 then (if Nat.gcd w 319411 != 1 then 319411 else 293459) else 292661))) else (if Nat.gcd w 347925127091044599268800100035821 != 1 then (if Nat.gcd w 21691373808390137 != 1 then (if Nat.gcd w 82584411641 != 1 then (if Nat.gcd w 292561 != 1 then 292561 else 282281) else 262657) else (if Nat.gcd w 68253563311 != 1 then (if Nat.gcd w 262321 != 1 then 262321 else 260191) else 235003)) else (if Nat.gcd w 11502110063175763 != 1 then (if Nat.gcd w 52650633583 != 1 then (if Nat.gcd w 232073 != 1 then 232073 else 226871) else 218461) else (if Nat.gcd w 215143 != 1 then 215143 else 201961)))) else (if Nat.gcd w 4750741331743943859142106048903572505469252502489597333753 != 1 then (if Nat.gcd w 41314312028881511405998374622687 != 1 then (if Nat.gcd w 7182209855727437 != 1 then (if Nat.gcd w 37820811137 != 1 then (if Nat.gcd w 199081 != 1 then 199081 else 189977) else 189901) else (if Nat.gcd w 32914930577 != 1 then (if Nat.gcd w 184417 != 1 then 184417 else 178481) else 174763)) else (if Nat.gcd w 4468423404300767 != 1 then (if Nat.gcd w 27587799077 != 1 then (if Nat.gcd w 169553 != 1 then 169553 else 162709) else 161971) else (if Nat.gcd w 160967 != 1 then 160967 else 159871))) else (if Nat.gcd w 12004812168907345260099769113421 != 1 then (if Nat.gcd w 3799509002925847 != 1 then (if Nat.gcd w 24585448729 != 1 then (if Nat.gcd w 158341 != 1 then 158341 else 155269) else 154543) else (if Nat.gcd w 22054329061 != 1 then (if Nat.gcd w 151201 != 1 then 151201 else 145861) else 143263)) else (if Nat.gcd w 2489066868851911 != 1 then (if Nat.gcd w 18990218041 != 1 then (if Nat.gcd w 139921 != 1 then 139921 else 135721) else 131071) else (if Nat.gcd w 128341 != 1 then 128341 else 125539)))))) else (if Nat.gcd w 28627348219172776134992313263244698749536832189247749797534722679320330719517493280560424611379251697706599021633847861538848901468739110163425657039833290100474482189017302470936517384578852251213788899735040488588178411 != 1 then (if Nat.gcd w 8273841671088974153058510384426431994111463115942508549575008723807527226053229310231116902916760972354796793383439 != 1 then (if Nat.gcd w 4831147843718060518816754982309162693490018724603343445359353 != 1 then (if Nat.gcd w 3179848591855478910215053931989 != 1 then (if Nat.gcd w 1852694969518433 != 1 then (if Nat.gcd w 15212334197 != 1 then (if Nat.gcd w 123757 != 1 then 123757 else 122921) else 121789) else (if Nat.gcd w 14631154319 != 1 then (if Nat.gcd w 121369 != 1 then 121369 else 120551) else 117307)) else (if Nat.gcd w 1432386257257649 != 1 then (if Nat.gcd w 12794989301 != 1 then (if Nat.gcd w 113233 != 1 then 113233 else 112997) else 111949) else (if Nat.gcd w 11253524441 != 1 then (if Nat.gcd w 111641 != 1 then 111641 else 100801) else 94253))) else (if Nat.gcd w 482003033350103579858036425081 != 1 then (if Nat.gcd w 759071831623493 != 1 then (if Nat.gcd w 8553789473 != 1 then (if Nat.gcd w 92723 != 1 then 92723 else 92251) else 88741) else (if Nat.gcd w 7466166733 != 1 then (if Nat.gcd w 86461 != 1 then 86461 else 86353) else 85049)) else (if Nat.gcd w 566284859727079 != 1 then (if Nat.gcd w 6961691353 != 1 then (if Nat.gcd w 83641 != 1 then 83641 else 83233) else 81343) else (if Nat.gcd w 80473 != 1 then 80473 else 77969)))) else (if Nat.gcd w 187364482089519785557571025322463046753225806005201061 != 1 then (if Nat.gcd w 155825079668388015417117131779 != 1 then (if Nat.gcd w 445525683950273 != 1 then (if Nat.gcd w 5895458363 != 1 then (if Nat.gcd w 76913 != 1 then 76913 else 76651) else 75571) else (if Nat.gcd w 5087871461 != 1 then (if Nat.gcd w 71821 != 1 then 71821 else 70841) else 68743)) else (if Nat.gcd w 286711804282493 != 1 then (if Nat.gcd w 4374808189 != 1 then (if Nat.gcd w 66739 != 1 then 66739 else 65551) else 65537) else (if Nat.gcd w 65353 != 1 then 65353 else 64171))) else (if Nat.gcd w 51101495311364094119672230187 != 1 then (if Nat.gcd w 243542104257761 != 1 then (if Nat.gcd w 3948413681 != 1 then (if Nat.gcd w 63601 != 1 then 63601 else 62081) else 61681) else (if Nat.gcd w 3543103327 != 1 then (if Nat.gcd w 59581 != 1 then 59581 else 59467) else 59221)) else (if Nat.gcd w 152677459482571 != 1 then (if Nat.gcd w 3121791553 != 1 then (if Nat.gcd w 55897 != 1 then 55897 else 55849) else 48907) else (if Nat.gcd w 48823 != 1 then 48823 else 48479))))) else (if Nat.gcd w 263681844122769864312687037474029836139232589077464160106864407082750114227538629367949933766555652989 != 1 then (if Nat.gcd w 1170743709104857691611972902280096046191278573137071 != 1 then (if Nat.gcd w 8411360873204395599278196431 != 1 then (if Nat.gcd w 98518523130631 != 1 then (if Nat.gcd w 2173890049 != 1 then (if Nat.gcd w 46649 != 1 then 46649 else 46601) else 45319) else (if Nat.gcd w 1954143211 != 1 then (if Nat.gcd w 44371 != 1 then 44371 else 44041) else 43691)) else (if Nat.gcd w 80085502836593 != 1 then (if Nat.gcd w 1903489241 != 1 then (if Nat.gcd w 43649 != 1 then 43649 else 43609) else 42073) else (if Nat.gcd w 41761 != 1 then 41761 else 41617))) else (if Nat.gcd w 3694832136900848572333798199 != 1 then (if Nat.gcd w 65779355346541 != 1 then (if Nat.gcd w 1679887513 != 1 then (if Nat.gcd w 41203 != 1 then 41203 else 40771) else 39157) else (if Nat.gcd w 1483586999 != 1 then (if Nat.gcd w 38971 != 1 then 38971 else 38069) else 37861)) else (if Nat.gcd w 49185675423421 != 1 then (if Nat.gcd w 1351663289 != 1 then (if Nat.gcd w 36809 != 1 then 36809 else 36721) else 36389) else (if Nat.gcd w 35911 != 1 then 35911 else 34511)))) else (if Nat.gcd w 20433066299604826694739321399331474109113641914369 != 1 then (if Nat.gcd w 920602766696872738749689827 != 1 then (if Nat.gcd w 32047909091489 != 1 then (if Nat.gcd w 1032105539 != 1 then (if Nat.gcd w 32611 != 1 then 32611 else 31649) else 31051) else (if Nat.gcd w 954251381 != 1 then (if Nat.gcd w 30941 != 1 then 30941 else 30841) else 30103)) else (if Nat.gcd w 26569976031959 != 1 then (if Nat.gcd w 897300869 != 1 then (if Nat.gcd w 29989 != 1 then 29989 else 29921) else 29611) else (if Nat.gcd w 29077 != 1 then 29077 else 28729))) else (if Nat.gcd w 385153747404505767396660253 != 1 then (if Nat.gcd w 21423566230093 != 1 then (if Nat.gcd w 796622401 != 1 then (if Nat.gcd w 28393 != 1 then 28393 else 28057) else 26893) else (if Nat.gcd w 721459159 != 1 then (if Nat.gcd w 26881 != 1 then 26881 else 26839) else 24919)) else (if Nat.gcd w 15195123689293 != 1 then (if Nat.gcd w 618416983 != 1 then (if Nat.gcd w 24889 != 1 then 24889 else 24847) else 24571) else (if Nat.gcd w 24061 != 1 then 24061 else 23893)))))))) else (if Nat.gcd w 8717320203972561474777774401863346111051083101148958028782836045161891783310759136042549940256384846182611668713662324609876031032039077343887655172275211545757894382737116472316225576483869523455520721784467196511417305577663328132206081860512895426741519142834507129231480725665443182848069365008205933512511873079860771610314246788097630812258894983709828644342219739509106212173353546278382558162252094044853651272808278136264433447588330448462163179116501007747564264134352610317704187761560603117361691302838733006026963707085195626438740854772160543505989109514739703332142911586134973051669182805369544502357470306228059711535298034302977473595764060883964200350531738496851949 != 1 then (if Nat.gcd w 429403108741603714804491924261292792936800106735169007505796917314817832485189218547256172598200260490390582857157512213089304696003648135016948502820448431620909788718933582004751942755074653948668378489273092107059642891278783137051335794507803973923377956956331583826173998945934300396607830847159286302618412509833022100110134409067904238529003562167479892401519803 != 1 then (if Nat.gcd w 15852990557158483849913327102814090210889393434669193636041855785430311268741662479902183368787824692022698959974043347557095570901492528493302503272592752683360989384585522963567268301447789 != 1 then (if Nat.gcd w 508179616561897837481483076735026957005293499918189631501215440895490999793233502913611663709095907 != 1 then (if Nat.gcd w 8524118407398188128427778129277023474547711623068177 != 1 then (if Nat.gcd w 133371140851749792526415273 != 1 then (if Nat.gcd w 12385182297349 != 1 then (if Nat.gcd w 537808081 != 1 then (if Nat.gcd w 23311 != 1 then 23311 else 23071) else 23029) else (if Nat.gcd w 494267471 != 1 then (if Nat.gcd w 22651 != 1 then 22651 else 21821) else 21787)) else (if Nat.gcd w 8734384663289 != 1 then (if Nat.gcd w 447206219 != 1 then (if Nat.gcd w 21491 != 1 then 21491 else 20809) else 19531) else (if Nat.gcd w 379118941 != 1 then (if Nat.gcd w 19501 != 1 then 19501 else 19441) else 19301))) else (if Nat.gcd w 38870405278882972877918701 != 1 then (if Nat.gcd w 6738717526313 != 1 then (if Nat.gcd w 359417437 != 1 then (if Nat.gcd w 19121 != 1 then 19121 else 18797) else 18749) else (if Nat.gcd w 323348843 != 1 then (if Nat.gcd w 18041 != 1 then 18041 else 17923) else 17839)) else (if Nat.gcd w 5355398590667 != 1 then (if Nat.gcd w 308650717 != 1 then (if Nat.gcd w 17707 != 1 then 17707 else 17431) else 17351) else (if Nat.gcd w 17293 != 1 then 17293 else 16561)))) else (if Nat.gcd w 10220927194142802109514625783292562226569974133 != 1 then (if Nat.gcd w 16272869092784490134072053 != 1 then (if Nat.gcd w 4296002316533 != 1 then (if Nat.gcd w 270171833 != 1 then (if Nat.gcd w 16493 != 1 then 16493 else 16381) else 15901) else (if Nat.gcd w 248534201 != 1 then (if Nat.gcd w 15797 != 1 then 15797 else 15733) else 15241)) else (if Nat.gcd w 3097925449973 != 1 then (if Nat.gcd w 215118773 != 1 then (if Nat.gcd w 14713 != 1 then 14713 else 14621) else 14401) else (if Nat.gcd w 14281 != 1 then 14281 else 14197))) else (if Nat.gcd w 7282866803399498274659873 != 1 then (if Nat.gcd w 2765788127593 != 1 then (if Nat.gcd w 197570407 != 1 then (if Nat.gcd w 14083 != 1 then 14083 else 14029) else 13999) else (if Nat.gcd w 194518553 != 1 then (if Nat.gcd w 13963 != 1 then 13963 else 13931) else 13537)) else (if Nat.gcd w 2429695282009 != 1 then (if Nat.gcd w 181036829 != 1 then (if Nat.gcd w 13469 != 1 then 13469 else 13441) else 13421) else (if Nat.gcd w 13267 != 1 then 13267 else 13001))))) else (if Nat.gcd w 301006244109486051076549918835248848185584407112472393552222086277153406929006962831234274099 != 1 then (if Nat.gcd w 3775924347353141596440621323128098452385209607203 != 1 then (if Nat.gcd w 2608549859457931845209951 != 1 then (if Nat.gcd w 1727359484449 != 1 then (if Nat.gcd w 145978153 != 1 then (if Nat.gcd w 12227 != 1 then 12227 else 11939) else 11833) else (if Nat.gcd w 135815921 != 1 then (if Nat.gcd w 11807 != 1 then 11807 else 11503) else 11119)) else (if Nat.gcd w 1293863015563 != 1 then (if Nat.gcd w 120325771 != 1 then (if Nat.gcd w 11093 != 1 then 11093 else 10847) else 10753) else (if Nat.gcd w 108585577 != 1 then (if Nat.gcd w 10529 != 1 then 10529 else 10313) else 10303))) else (if Nat.gcd w 1055834053430035723184251 != 1 then (if Nat.gcd w 1075495466599 != 1 then (if Nat.gcd w 105513143 != 1 then (if Nat.gcd w 10301 != 1 then 10301 else 10243) else 10193) else (if Nat.gcd w 100761443 != 1 then (if Nat.gcd w 10039 != 1 then 10039 else 10037) else 9743)) else (if Nat.gcd w 886459730059 != 1 then (if Nat.gcd w 93914581 != 1 then (if Nat.gcd w 9721 != 1 then 9721 else 9661) else 9439) else (if Nat.gcd w 9277 != 1 then 9277 else 9181)))) else (if Nat.gcd w 18200170852304851836177325240724027583283283 != 1 then (if Nat.gcd w 481666525182730374593177 != 1 then (if Nat.gcd w 749235014207 != 1 then (if Nat.gcd w 83704057 != 1 then (if Nat.gcd w 9161 != 1 then 9161 else 9137) else 8951) else (if Nat.gcd w 75393193 != 1 then (if Nat.gcd w 8719 != 1 then 8719 else 8647) else 8527)) else (if Nat.gcd w 569447173969 != 1 then (if Nat.gcd w 69368641 != 1 then (if Nat.gcd w 8389 != 1 then 8389 else 8269) else 8209) else (if Nat.gcd w 8191 != 1 then 8191 else 8101))) else (if Nat.gcd w 235882040111905801468759 != 1 then (if Nat.gcd w 504747498833 != 1 then (if Nat.gcd w 64160099 != 1 then (if Nat.gcd w 8011 != 1 then 8011 else 8009) else 7867) else (if Nat.gcd w 60699677 != 1 then (if Nat.gcd w 7793 != 1 then 7793 else 7789) else 7699)) else (if Nat.gcd w 413888788981 != 1 then (if Nat.gcd w 56534461 != 1 then (if Nat.gcd w 7549 != 1 then 7549 else 7489) else 7321) else (if Nat.gcd w 7207 != 1 then 7207 else 7027)))))) else (if Nat.gcd w 6528296314799324928171683874403002342740510176216795634743089266269617043925599825012389394539535065449592126098589261726765777920991058960887240070057535091522356821 != 1 then (if Nat.gcd w 169584656888130439819890475931811002254259450762808010791688327127236322840912666977453 != 1 then (if Nat.gcd w 2829615193670129379730206846543501037447428263 != 1 then (if Nat.gcd w 67948522089221466199979 != 1 then (if Nat.gcd w 288965372221 != 1 then (if Nat.gcd w 44586541 != 1 then (if Nat.gcd w 6829 != 1 then 6829 else 6529) else 6481) else (if Nat.gcd w 38278393 != 1 then (if Nat.gcd w 6211 != 1 then 6211 else 6163) else 6143)) else (if Nat.gcd w 222282133867 != 1 then (if Nat.gcd w 36868823 != 1 then (if Nat.gcd w 6091 != 1 then 6091 else 6053) else 6029) else (if Nat.gcd w 33568411 != 1 then (if Nat.gcd w 5839 != 1 then 5839 else 5749) else 5581))) else (if Nat.gcd w 20014037902159559764889 != 1 then (if Nat.gcd w 148338746837 != 1 then (if Nat.gcd w 28357627 != 1 then (if Nat.gcd w 5419 != 1 then 5419 else 5233) else 5231) else (if Nat.gcd w 26418871 != 1 then (if Nat.gcd w 5167 != 1 then 5167 else 5113) else 5107)) else (if Nat.gcd w 125489042971 != 1 then (if Nat.gcd w 25438687 != 1 then (if Nat.gcd w 5101 != 1 then 5101 else 4987) else 4933) else (if Nat.gcd w 4909 != 1 then 4909 else 4861)))) else (if Nat.gcd w 13216261636329743086756296154724679524311 != 1 then (if Nat.gcd w 9482965287027570938191 != 1 then (if Nat.gcd w 101065249361 != 1 then (if Nat.gcd w 21956387 != 1 then (if Nat.gcd w 4733 != 1 then 4733 else 4639) else 4603) else (if Nat.gcd w 20939551 != 1 then (if Nat.gcd w 4591 != 1 then 4591 else 4561) else 4481)) else (if Nat.gcd w 79926268223 != 1 then (if Nat.gcd w 18890633 != 1 then (if Nat.gcd w 4423 != 1 then 4423 else 4271) else 4231) else (if Nat.gcd w 4219 != 1 then 4219 else 4133))) else (if Nat.gcd w 4136549792581664366659 != 1 then (if Nat.gcd w 67430673389 != 1 then (if Nat.gcd w 16653661 != 1 then (if Nat.gcd w 4111 != 1 then 4111 else 4051) else 4049) else (if Nat.gcd w 15806551 != 1 then (if Nat.gcd w 4021 != 1 then 4021 else 3931) else 3881)) else (if Nat.gcd w 54216723259 != 1 then (if Nat.gcd w 14760883 != 1 then (if Nat.gcd w 3851 != 1 then 3851 else 3833) else 3673) else (if Nat.gcd w 3637 != 1 then 3637 else 3571))))) else (if Nat.gcd w 48757816039330003738890126852089045026437732263489004722532520797459381902713 != 1 then (if Nat.gcd w 534675003420610094290299987936066202753 != 1 then (if Nat.gcd w 1635641365582646624491 != 1 then (if Nat.gcd w 42391403731 != 1 then (if Nat.gcd w 12262483 != 1 then (if Nat.gcd w 3541 != 1 then 3541 else 3463) else 3457) else (if Nat.gcd w 11688661 != 1 then (if Nat.gcd w 3449 != 1 then 3449 else 3389) else 3301)) else (if Nat.gcd w 33388238579 != 1 then (if Nat.gcd w 10535891 != 1 then (if Nat.gcd w 3271 != 1 then 3271 else 3221) else 3169) else (if Nat.gcd w 3137 != 1 then 3137 else 3121))) else (if Nat.gcd w 626345746198154592499 != 1 then (if Nat.gcd w 28043418077 != 1 then (if Nat.gcd w 9350923 != 1 then (if Nat.gcd w 3079 != 1 then 3079 else 3037) else 2999) else (if Nat.gcd w 8002457 != 1 then (if Nat.gcd w 2857 != 1 then 2857 else 2801) else 2791)) else (if Nat.gcd w 20938470491 != 1 then (if Nat.gcd w 7666961 != 1 then (if Nat.gcd w 2789 != 1 then 2789 else 2749) else 2731) else (if Nat.gcd w 2657 != 1 then 2657 else 2617)))) else (if Nat.gcd w 14809948094388866580365502271887859679 != 1 then (if Nat.gcd w 230831074100330753297 != 1 then (if Nat.gcd w 16366894183 != 1 then (if Nat.gcd w 6492223 != 1 then (if Nat.gcd w 2557 != 1 then 2557 else 2539) else 2521) else (if Nat.gcd w 5903531 != 1 then (if Nat.gcd w 2467 != 1 then 2467 else 2393) else 2389)) else (if Nat.gcd w 12561724753 != 1 then (if Nat.gcd w 5507113 != 1 then (if Nat.gcd w 2383 != 1 then 2383 else 2311) else 2281) else (if Nat.gcd w 2269 != 1 then 2269 else 2251))) else (if Nat.gcd w 112440293796856922167 != 1 then (if Nat.gcd w 11124196103 != 1 then (if Nat.gcd w 5008643 != 1 then (if Nat.gcd w 2239 != 1 then 2239 else 2237) else 2221) else (if Nat.gcd w 4721029 != 1 then (if Nat.gcd w 2203 != 1 then 2203 else 2143) else 2141)) else (if Nat.gcd w 9194480731 != 1 then (if Nat.gcd w 4414057 != 1 then (if Nat.gcd w 2113 != 1 then 2113 else 2089) else 2083) else (if Nat.gcd w 2053 != 1 then 2053 else 2029))))))) else (if Nat.gcd w 60007892160217799520855062968054802383049950550775882425753214993288483611853321404740450982574861366603630684067091383480695496064098281775349546428993448991081973822605221296213709280540600112542027695563804663918038688023098785177377607940134094442864609216402990527 != 1 then (if Nat.gcd w 26091331421040424314229958636875715795307223231392230291843217011664317539970886591114990601575581918291186187907558635324878549925635703978527 != 1 then (if Nat.gcd w 370639432246041443902542484876391853210985892419488085836718745890968831631 != 1 then (if Nat.gcd w 1626359433551569170673027934118274066031 != 1 then (if Nat.gcd w 51753430122942857003 != 1 then (if Nat.gcd w 7801338481 != 1 then (if Nat.gcd w 4040051 != 1 then (if Nat.gcd w 2017 != 1 then 2017 else 2003) else 1931) else (if Nat.gcd w 3545653 != 1 then (if Nat.gcd w 1889 != 1 then 1889 else 1877) else 1871)) else (if Nat.gcd w 5976011563 != 1 then (if Nat.gcd w 3351661 != 1 then (if Nat.gcd w 1861 != 1 then 1861 else 1801) else 1783) else (if Nat.gcd w 3051973 != 1 then (if Nat.gcd w 1753 != 1 then 1753 else 1741) else 1723))) else (if Nat.gcd w 21186802316649745469 != 1 then (if Nat.gcd w 4800723283 != 1 then (if Nat.gcd w 2876407 != 1 then (if Nat.gcd w 1699 != 1 then 1699 else 1693) else 1669) else (if Nat.gcd w 2712509 != 1 then (if Nat.gcd w 1657 != 1 then 1657 else 1637) else 1627)) else (if Nat.gcd w 4207008857 != 1 then (if Nat.gcd w 2614673 != 1 then (if Nat.gcd w 1621 != 1 then 1621 else 1613) else 1609) else (if Nat.gcd w 1601 != 1 then 1601 else 1597)))) else (if Nat.gcd w 23645295383409699945711850089455537 != 1 then (if Nat.gcd w 7840067526137509381 != 1 then (if Nat.gcd w 3050087609 != 1 then (if Nat.gcd w 2134421 != 1 then (if Nat.gcd w 1471 != 1 then 1471 else 1451) else 1429) else (if Nat.gcd w 1945829 != 1 then (if Nat.gcd w 1409 != 1 then 1409 else 1381) else 1321)) else (if Nat.gcd w 2039970467 != 1 then (if Nat.gcd w 1633283 != 1 then (if Nat.gcd w 1279 != 1 then 1279 else 1277) else 1249) else (if Nat.gcd w 1231 != 1 then 1231 else 1201))) else (if Nat.gcd w 2214138296980636979 != 1 then (if Nat.gcd w 1591776601 != 1 then (if Nat.gcd w 1382951 != 1 then (if Nat.gcd w 1181 != 1 then 1181 else 1171) else 1151) else (if Nat.gcd w 1261093 != 1 then (if Nat.gcd w 1129 != 1 then 1129 else 1117) else 1103)) else (if Nat.gcd w 1262940733 != 1 then (if Nat.gcd w 1188091 != 1 then (if Nat.gcd w 1093 != 1 then 1093 else 1087) else 1063) else (if Nat.gcd w 1051 != 1 then 1051 else 1013))))) else (if Nat.gcd w 31811384062520161955582640990891209481134860686321279480509537723 != 1 then (if Nat.gcd w 380966623471366145362327751465327 != 1 then (if Nat.gcd w 774358108539233213 != 1 then (if Nat.gcd w 982920377 != 1 then (if Nat.gcd w 999919 != 1 then (if Nat.gcd w 1009 != 1 then 1009 else 991) else 983) else (if Nat.gcd w 864779 != 1 then (if Nat.gcd w 941 != 1 then 941 else 919) else 911)) else (if Nat.gcd w 668299433 != 1 then (if Nat.gcd w 774391 != 1 then (if Nat.gcd w 883 != 1 then 883 else 877) else 863) else (if Nat.gcd w 859 != 1 then 859 else 857))) else (if Nat.gcd w 309837895305963223 != 1 then (if Nat.gcd w 575204137 != 1 then (if Nat.gcd w 695531 != 1 then (if Nat.gcd w 839 != 1 then 839 else 829) else 827) else (if Nat.gcd w 665831 != 1 then (if Nat.gcd w 821 != 1 then 821 else 811) else 809)) else (if Nat.gcd w 467821919 != 1 then (if Nat.gcd w 608351 != 1 then (if Nat.gcd w 787 != 1 then 787 else 773) else 769) else (if Nat.gcd w 761 != 1 then 761 else 757)))) else (if Nat.gcd w 24941268257381899515551744894743 != 1 then (if Nat.gcd w 157993952923840183 != 1 then (if Nat.gcd w 412356827 != 1 then (if Nat.gcd w 557993 != 1 then (if Nat.gcd w 751 != 1 then 751 else 743) else 739) else (if Nat.gcd w 532891 != 1 then (if Nat.gcd w 733 != 1 then 733 else 727) else 719)) else (if Nat.gcd w 343433219 != 1 then (if Nat.gcd w 497009 != 1 then (if Nat.gcd w 709 != 1 then 709 else 701) else 691) else (if Nat.gcd w 683 != 1 then 683 else 673))) else (if Nat.gcd w 54704964739267247 != 1 then (if Nat.gcd w 257345147 != 1 then (if Nat.gcd w 417091 != 1 then (if Nat.gcd w 661 != 1 then 661 else 631) else 617) else (if Nat.gcd w 368413 != 1 then (if Nat.gcd w 613 != 1 then 613 else 601) else 577)) else (if Nat.gcd w 179060461 != 1 then (if Nat.gcd w 321473 != 1 then (if Nat.gcd w 571 != 1 then 571 else 563) else 557) else (if Nat.gcd w 547 != 1 then 547 else 541)))))) else (if Nat.gcd w 902201153261617003774955235445632285874908690298657660553291050194059203611189678199560116490263709943061971358707 != 1 then (if Nat.gcd w 4797487275123575797193748000715708603735390954817773104656611 != 1 then (if Nat.gcd w 151624023446353085867530642080091 != 1 then (if Nat.gcd w 17092564102090369 != 1 then (if Nat.gcd w 138693847 != 1 then (if Nat.gcd w 272483 != 1 then (if Nat.gcd w 523 != 1 then 523 else 521) else 509) else (if Nat.gcd w 250997 != 1 then (if Nat.gcd w 503 != 1 then 503 else 499) else 491)) else (if Nat.gcd w 103935053 != 1 then (if Nat.gcd w 227429 != 1 then (if Nat.gcd w 487 != 1 then 487 else 467) else 457) else (if Nat.gcd w 197111 != 1 then (if Nat.gcd w 449 != 1 then 449 else 439) else 433))) else (if Nat.gcd w 4950300653585237 != 1 then (if Nat.gcd w 76027969 != 1 then (if Nat.gcd w 181451 != 1 then (if Nat.gcd w 431 != 1 then 431 else 421) else 419) else (if Nat.gcd w 164009 != 1 then (if Nat.gcd w 409 != 1 then 409 else 401) else 397)) else (if Nat.gcd w 51881689 != 1 then (if Nat.gcd w 141367 != 1 then (if Nat.gcd w 379 != 1 then 379 else 373) else 367) else (if Nat.gcd w 353 != 1 then 353 else 349)))) else (if Nat.gcd w 1696892594274985369103718871 != 1 then (if Nat.gcd w 1056720807196099 != 1 then (if Nat.gcd w 35360399 != 1 then (if Nat.gcd w 111547 != 1 then (if Nat.gcd w 337 != 1 then 337 else 331) else 317) else (if Nat.gcd w 97343 != 1 then (if Nat.gcd w 313 != 1 then 313 else 311) else 307)) else (if Nat.gcd w 22027871 != 1 then (if Nat.gcd w 79523 != 1 then (if Nat.gcd w 283 != 1 then 283 else 281) else 277) else (if Nat.gcd w 271 != 1 then 271 else 269))) else (if Nat.gcd w 227684495568347 != 1 then (if Nat.gcd w 16965341 != 1 then (if Nat.gcd w 67591 != 1 then (if Nat.gcd w 263 != 1 then 263 else 257) else 251) else (if Nat.gcd w 57599 != 1 then (if Nat.gcd w 241 != 1 then 241 else 239) else 233)) else (if Nat.gcd w 11592209 != 1 then (if Nat.gcd w 51983 != 1 then (if Nat.gcd w 229 != 1 then 229 else 227) else 223) else (if Nat.gcd w 211 != 1 then 211 else 199))))) else (if Nat.gcd w 146764492647036626206590616592743807189786146361 != 1 then (if Nat.gcd w 3913826370181318129301491 != 1 then (if Nat.gcd w 40703767729297 != 1 then (if Nat.gcd w 7262011 != 1 then (if Nat.gcd w 38021 != 1 then (if Nat.gcd w 197 != 1 then 197 else 193) else 191) else (if Nat.gcd w 32399 != 1 then (if Nat.gcd w 181 != 1 then 181 else 179) else 173)) else (if Nat.gcd w 4273697 != 1 then (if Nat.gcd w 27221 != 1 then (if Nat.gcd w 167 != 1 then 167 else 163) else 157) else (if Nat.gcd w 151 != 1 then 151 else 149))) else (if Nat.gcd w 3902252121947 != 1 then (if Nat.gcd w 2494633 != 1 then (if Nat.gcd w 19043 != 1 then (if Nat.gcd w 139 != 1 then 139 else 137) else 131) else (if Nat.gcd w 14351 != 1 then (if Nat.gcd w 127 != 1 then 127 else 113) else 109)) else (if Nat.gcd w 1113121 != 1 then (if Nat.gcd w 11021 != 1 then (if Nat.gcd w 107 != 1 then 107 else 103) else 101) else (if Nat.gcd w 97 != 1 then 97 else 89)))) else (if Nat.gcd w 35988942183055991959 != 1 then (if Nat.gcd w 138896412997 != 1 then (if Nat.gcd w 478661 != 1 then (if Nat.gcd w 6557 != 1 then (if Nat.gcd w 83 != 1 then 83 else 79) else 73) else (if Nat.gcd w 4757 != 1 then (if Nat.gcd w 71 != 1 then 71 else 67) else 61)) else (if Nat.gcd w 146969 != 1 then (if Nat.gcd w 3127 != 1 then (if Nat.gcd w 59 != 1 then 59 else 53) else 47) else (if Nat.gcd w 43 != 1 then 43 else 41))) else (if Nat.gcd w 247110827 != 1 then (if Nat.gcd w 33263 != 1 then (if Nat.gcd w 1147 != 1 then (if Nat.gcd w 37 != 1 then 37 else 31) else 29) else (if Nat.gcd w 437 != 1 then (if Nat.gcd w 23 != 1 then 23 else 19) else 17)) else (if Nat.gcd w 1001 != 1 then (if Nat.gcd w 143 != 1 then (if Nat.gcd w 13 != 1 then 13 else 11) else 7) else (if Nat.gcd w 5 != 1 then 5 else 3)))))))))
private def pp3 : PLift (Nat.Prime 3) := ⟨by decide +kernel⟩
private def pp5 : PLift (Nat.Prime 5) := ⟨by decide +kernel⟩
private def pp7 : PLift (Nat.Prime 7) := ⟨by decide +kernel⟩
private def pp11 : PLift (Nat.Prime 11) := ⟨by decide +kernel⟩
private def pp13 : PLift (Nat.Prime 13) := ⟨by decide +kernel⟩
private def pp17 : PLift (Nat.Prime 17) := ⟨by decide +kernel⟩
private def pp19 : PLift (Nat.Prime 19) := ⟨by decide +kernel⟩
private def pp23 : PLift (Nat.Prime 23) := ⟨by decide +kernel⟩
private def pp29 : PLift (Nat.Prime 29) := ⟨by decide +kernel⟩
private def pp31 : PLift (Nat.Prime 31) := ⟨by decide +kernel⟩
private def pp37 : PLift (Nat.Prime 37) := ⟨by decide +kernel⟩
private def pp41 : PLift (Nat.Prime 41) := ⟨by decide +kernel⟩
private def pp43 : PLift (Nat.Prime 43) := ⟨by decide +kernel⟩
private def pp47 : PLift (Nat.Prime 47) := ⟨by decide +kernel⟩
private def pp53 : PLift (Nat.Prime 53) := ⟨by decide +kernel⟩
private def pp59 : PLift (Nat.Prime 59) := ⟨by decide +kernel⟩
private def pp61 : PLift (Nat.Prime 61) := ⟨by decide +kernel⟩
private def pp67 : PLift (Nat.Prime 67) := ⟨by decide +kernel⟩
private def pp71 : PLift (Nat.Prime 71) := ⟨by decide +kernel⟩
private def pp73 : PLift (Nat.Prime 73) := ⟨by decide +kernel⟩
private def pp79 : PLift (Nat.Prime 79) := ⟨by decide +kernel⟩
private def pp83 : PLift (Nat.Prime 83) := ⟨by decide +kernel⟩
private def pp89 : PLift (Nat.Prime 89) := ⟨by decide +kernel⟩
private def pp97 : PLift (Nat.Prime 97) := ⟨by decide +kernel⟩
private def pp101 : PLift (Nat.Prime 101) := ⟨by decide +kernel⟩
private def pp103 : PLift (Nat.Prime 103) := ⟨by decide +kernel⟩
private def pp107 : PLift (Nat.Prime 107) := ⟨by decide +kernel⟩
private def pp109 : PLift (Nat.Prime 109) := ⟨by decide +kernel⟩
private def pp113 : PLift (Nat.Prime 113) := ⟨by decide +kernel⟩
private def pp127 : PLift (Nat.Prime 127) := ⟨by decide +kernel⟩
private def pp131 : PLift (Nat.Prime 131) := ⟨by decide +kernel⟩
private def pp137 : PLift (Nat.Prime 137) := ⟨by decide +kernel⟩
private def pp139 : PLift (Nat.Prime 139) := ⟨by decide +kernel⟩
private def pp149 : PLift (Nat.Prime 149) := ⟨by decide +kernel⟩
private def pp151 : PLift (Nat.Prime 151) := ⟨by decide +kernel⟩
private def pp157 : PLift (Nat.Prime 157) := ⟨by decide +kernel⟩
private def pp163 : PLift (Nat.Prime 163) := ⟨by decide +kernel⟩
private def pp167 : PLift (Nat.Prime 167) := ⟨by decide +kernel⟩
private def pp173 : PLift (Nat.Prime 173) := ⟨by decide +kernel⟩
private def pp179 : PLift (Nat.Prime 179) := ⟨by decide +kernel⟩
private def pp181 : PLift (Nat.Prime 181) := ⟨by decide +kernel⟩
private def pp191 : PLift (Nat.Prime 191) := ⟨by decide +kernel⟩
private def pp193 : PLift (Nat.Prime 193) := ⟨by decide +kernel⟩
private def pp197 : PLift (Nat.Prime 197) := ⟨by decide +kernel⟩
private def pp199 : PLift (Nat.Prime 199) := ⟨by decide +kernel⟩
private def pp211 : PLift (Nat.Prime 211) := ⟨by decide +kernel⟩
private def pp223 : PLift (Nat.Prime 223) := ⟨by decide +kernel⟩
private def pp227 : PLift (Nat.Prime 227) := ⟨by decide +kernel⟩
private def pp229 : PLift (Nat.Prime 229) := ⟨by decide +kernel⟩
private def pp233 : PLift (Nat.Prime 233) := ⟨by decide +kernel⟩
private def pp239 : PLift (Nat.Prime 239) := ⟨by decide +kernel⟩
private def pp241 : PLift (Nat.Prime 241) := ⟨by decide +kernel⟩
private def pp251 : PLift (Nat.Prime 251) := ⟨by decide +kernel⟩
private def pp2 : PLift (Nat.Prime 2) := ⟨by decide +kernel⟩
private def pp257 : PLift (Nat.Prime 257) := ⟨certify 257 3 [2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, trivial⟩⟩
private def pp263 : PLift (Nat.Prime 263) := ⟨certify 263 5 [2, 131] (by decide +kernel)
  ⟨pp2.down, pp131.down, trivial⟩⟩
private def pp269 : PLift (Nat.Prime 269) := ⟨certify 269 2 [2, 2, 67] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp67.down, trivial⟩⟩
private def pp271 : PLift (Nat.Prime 271) := ⟨certify 271 6 [2, 3, 3, 3, 5] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, trivial⟩⟩
private def pp277 : PLift (Nat.Prime 277) := ⟨certify 277 5 [2, 2, 3, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp23.down, trivial⟩⟩
private def pp281 : PLift (Nat.Prime 281) := ⟨certify 281 3 [2, 2, 2, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp7.down, trivial⟩⟩
private def pp283 : PLift (Nat.Prime 283) := ⟨certify 283 3 [2, 3, 47] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp47.down, trivial⟩⟩
private def pp307 : PLift (Nat.Prime 307) := ⟨certify 307 5 [2, 3, 3, 17] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp17.down, trivial⟩⟩
private def pp311 : PLift (Nat.Prime 311) := ⟨certify 311 17 [2, 5, 31] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp31.down, trivial⟩⟩
private def pp313 : PLift (Nat.Prime 313) := ⟨certify 313 10 [2, 2, 2, 3, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp13.down, trivial⟩⟩
private def pp317 : PLift (Nat.Prime 317) := ⟨certify 317 2 [2, 2, 79] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp79.down, trivial⟩⟩
private def pp331 : PLift (Nat.Prime 331) := ⟨certify 331 3 [2, 3, 5, 11] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp11.down, trivial⟩⟩
private def pp337 : PLift (Nat.Prime 337) := ⟨certify 337 10 [2, 2, 2, 2, 3, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, trivial⟩⟩
private def pp349 : PLift (Nat.Prime 349) := ⟨certify 349 2 [2, 2, 3, 29] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp29.down, trivial⟩⟩
private def pp353 : PLift (Nat.Prime 353) := ⟨certify 353 3 [2, 2, 2, 2, 2, 11] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp11.down, trivial⟩⟩
private def pp367 : PLift (Nat.Prime 367) := ⟨certify 367 6 [2, 3, 61] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp61.down, trivial⟩⟩
private def pp373 : PLift (Nat.Prime 373) := ⟨certify 373 2 [2, 2, 3, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp31.down, trivial⟩⟩
private def pp379 : PLift (Nat.Prime 379) := ⟨certify 379 2 [2, 3, 3, 3, 7] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp7.down, trivial⟩⟩
private def pp397 : PLift (Nat.Prime 397) := ⟨certify 397 5 [2, 2, 3, 3, 11] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp11.down, trivial⟩⟩
private def pp401 : PLift (Nat.Prime 401) := ⟨certify 401 3 [2, 2, 2, 2, 5, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp5.down, trivial⟩⟩
private def pp409 : PLift (Nat.Prime 409) := ⟨certify 409 21 [2, 2, 2, 3, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp17.down, trivial⟩⟩
private def pp419 : PLift (Nat.Prime 419) := ⟨certify 419 2 [2, 11, 19] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp19.down, trivial⟩⟩
private def pp421 : PLift (Nat.Prime 421) := ⟨certify 421 2 [2, 2, 3, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, trivial⟩⟩
private def pp431 : PLift (Nat.Prime 431) := ⟨certify 431 7 [2, 5, 43] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp43.down, trivial⟩⟩
private def pp433 : PLift (Nat.Prime 433) := ⟨certify 433 5 [2, 2, 2, 2, 3, 3, 3] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, trivial⟩⟩
private def pp439 : PLift (Nat.Prime 439) := ⟨certify 439 15 [2, 3, 73] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp73.down, trivial⟩⟩
private def pp449 : PLift (Nat.Prime 449) := ⟨certify 449 3 [2, 2, 2, 2, 2, 2, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp7.down, trivial⟩⟩
private def pp457 : PLift (Nat.Prime 457) := ⟨certify 457 13 [2, 2, 2, 3, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp19.down, trivial⟩⟩
private def pp467 : PLift (Nat.Prime 467) := ⟨certify 467 2 [2, 233] (by decide +kernel)
  ⟨pp2.down, pp233.down, trivial⟩⟩
private def pp487 : PLift (Nat.Prime 487) := ⟨certify 487 3 [2, 3, 3, 3, 3, 3] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp3.down, trivial⟩⟩
private def pp491 : PLift (Nat.Prime 491) := ⟨certify 491 2 [2, 5, 7, 7] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp7.down, trivial⟩⟩
private def pp499 : PLift (Nat.Prime 499) := ⟨certify 499 7 [2, 3, 83] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp83.down, trivial⟩⟩
private def pp503 : PLift (Nat.Prime 503) := ⟨certify 503 5 [2, 251] (by decide +kernel)
  ⟨pp2.down, pp251.down, trivial⟩⟩
private def pp509 : PLift (Nat.Prime 509) := ⟨certify 509 2 [2, 2, 127] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp127.down, trivial⟩⟩
private def pp521 : PLift (Nat.Prime 521) := ⟨certify 521 3 [2, 2, 2, 5, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp13.down, trivial⟩⟩
private def pp523 : PLift (Nat.Prime 523) := ⟨certify 523 2 [2, 3, 3, 29] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp29.down, trivial⟩⟩
private def pp541 : PLift (Nat.Prime 541) := ⟨certify 541 2 [2, 2, 3, 3, 3, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, trivial⟩⟩
private def pp547 : PLift (Nat.Prime 547) := ⟨certify 547 2 [2, 3, 7, 13] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp13.down, trivial⟩⟩
private def pp557 : PLift (Nat.Prime 557) := ⟨certify 557 2 [2, 2, 139] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp139.down, trivial⟩⟩
private def pp563 : PLift (Nat.Prime 563) := ⟨certify 563 2 [2, 281] (by decide +kernel)
  ⟨pp2.down, pp281.down, trivial⟩⟩
private def pp571 : PLift (Nat.Prime 571) := ⟨certify 571 3 [2, 3, 5, 19] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp19.down, trivial⟩⟩
private def pp577 : PLift (Nat.Prime 577) := ⟨certify 577 5 [2, 2, 2, 2, 2, 2, 3, 3] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, trivial⟩⟩
private def pp601 : PLift (Nat.Prime 601) := ⟨certify 601 7 [2, 2, 2, 3, 5, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, trivial⟩⟩
private def pp613 : PLift (Nat.Prime 613) := ⟨certify 613 2 [2, 2, 3, 3, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp17.down, trivial⟩⟩
private def pp617 : PLift (Nat.Prime 617) := ⟨certify 617 3 [2, 2, 2, 7, 11] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp7.down, pp11.down, trivial⟩⟩
private def pp631 : PLift (Nat.Prime 631) := ⟨certify 631 3 [2, 3, 3, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, trivial⟩⟩
private def pp661 : PLift (Nat.Prime 661) := ⟨certify 661 2 [2, 2, 3, 5, 11] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp11.down, trivial⟩⟩
private def pp673 : PLift (Nat.Prime 673) := ⟨certify 673 5 [2, 2, 2, 2, 2, 3, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, trivial⟩⟩
private def pp683 : PLift (Nat.Prime 683) := ⟨certify 683 5 [2, 11, 31] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp31.down, trivial⟩⟩
private def pp691 : PLift (Nat.Prime 691) := ⟨certify 691 3 [2, 3, 5, 23] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp23.down, trivial⟩⟩
private def pp701 : PLift (Nat.Prime 701) := ⟨certify 701 2 [2, 2, 5, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp5.down, pp7.down, trivial⟩⟩
private def pp709 : PLift (Nat.Prime 709) := ⟨certify 709 2 [2, 2, 3, 59] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp59.down, trivial⟩⟩
private def pp359 : PLift (Nat.Prime 359) := ⟨certify 359 7 [2, 179] (by decide +kernel)
  ⟨pp2.down, pp179.down, trivial⟩⟩
private def pp719 : PLift (Nat.Prime 719) := ⟨certify 719 11 [2, 359] (by decide +kernel)
  ⟨pp2.down, pp359.down, trivial⟩⟩
private def pp727 : PLift (Nat.Prime 727) := ⟨certify 727 5 [2, 3, 11, 11] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp11.down, pp11.down, trivial⟩⟩
private def pp733 : PLift (Nat.Prime 733) := ⟨certify 733 6 [2, 2, 3, 61] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp61.down, trivial⟩⟩
private def pp739 : PLift (Nat.Prime 739) := ⟨certify 739 3 [2, 3, 3, 41] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp41.down, trivial⟩⟩
private def pp743 : PLift (Nat.Prime 743) := ⟨certify 743 5 [2, 7, 53] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp53.down, trivial⟩⟩
private def pp751 : PLift (Nat.Prime 751) := ⟨certify 751 3 [2, 3, 5, 5, 5] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp5.down, trivial⟩⟩
private def pp757 : PLift (Nat.Prime 757) := ⟨certify 757 2 [2, 2, 3, 3, 3, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp7.down, trivial⟩⟩
private def pp761 : PLift (Nat.Prime 761) := ⟨certify 761 6 [2, 2, 2, 5, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp19.down, trivial⟩⟩
private def pp769 : PLift (Nat.Prime 769) := ⟨certify 769 11 [2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, trivial⟩⟩
private def pp773 : PLift (Nat.Prime 773) := ⟨certify 773 2 [2, 2, 193] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp193.down, trivial⟩⟩
private def pp787 : PLift (Nat.Prime 787) := ⟨certify 787 2 [2, 3, 131] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp131.down, trivial⟩⟩
private def pp809 : PLift (Nat.Prime 809) := ⟨certify 809 3 [2, 2, 2, 101] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp101.down, trivial⟩⟩
private def pp811 : PLift (Nat.Prime 811) := ⟨certify 811 3 [2, 3, 3, 3, 3, 5] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, trivial⟩⟩
private def pp821 : PLift (Nat.Prime 821) := ⟨certify 821 2 [2, 2, 5, 41] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp41.down, trivial⟩⟩
private def pp827 : PLift (Nat.Prime 827) := ⟨certify 827 2 [2, 7, 59] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp59.down, trivial⟩⟩
private def pp829 : PLift (Nat.Prime 829) := ⟨certify 829 2 [2, 2, 3, 3, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp23.down, trivial⟩⟩
private def pp839 : PLift (Nat.Prime 839) := ⟨certify 839 11 [2, 419] (by decide +kernel)
  ⟨pp2.down, pp419.down, trivial⟩⟩
private def pp857 : PLift (Nat.Prime 857) := ⟨certify 857 3 [2, 2, 2, 107] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp107.down, trivial⟩⟩
private def pp859 : PLift (Nat.Prime 859) := ⟨certify 859 2 [2, 3, 11, 13] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp11.down, pp13.down, trivial⟩⟩
private def pp863 : PLift (Nat.Prime 863) := ⟨certify 863 5 [2, 431] (by decide +kernel)
  ⟨pp2.down, pp431.down, trivial⟩⟩
private def pp877 : PLift (Nat.Prime 877) := ⟨certify 877 2 [2, 2, 3, 73] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp73.down, trivial⟩⟩
private def pp883 : PLift (Nat.Prime 883) := ⟨certify 883 2 [2, 3, 3, 7, 7] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp7.down, trivial⟩⟩
private def pp911 : PLift (Nat.Prime 911) := ⟨certify 911 17 [2, 5, 7, 13] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp13.down, trivial⟩⟩
private def pp919 : PLift (Nat.Prime 919) := ⟨certify 919 7 [2, 3, 3, 3, 17] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp17.down, trivial⟩⟩
private def pp941 : PLift (Nat.Prime 941) := ⟨certify 941 2 [2, 2, 5, 47] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp47.down, trivial⟩⟩
private def pp983 : PLift (Nat.Prime 983) := ⟨certify 983 5 [2, 491] (by decide +kernel)
  ⟨pp2.down, pp491.down, trivial⟩⟩
private def pp991 : PLift (Nat.Prime 991) := ⟨certify 991 6 [2, 3, 3, 5, 11] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp11.down, trivial⟩⟩
private def pp1009 : PLift (Nat.Prime 1009) := ⟨certify 1009 11 [2, 2, 2, 2, 3, 3, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp7.down, trivial⟩⟩
private def pp1013 : PLift (Nat.Prime 1013) := ⟨certify 1013 3 [2, 2, 11, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp11.down, pp23.down, trivial⟩⟩
private def pp1051 : PLift (Nat.Prime 1051) := ⟨certify 1051 7 [2, 3, 5, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp7.down, trivial⟩⟩
private def pp1063 : PLift (Nat.Prime 1063) := ⟨certify 1063 3 [2, 3, 3, 59] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp59.down, trivial⟩⟩
private def pp1087 : PLift (Nat.Prime 1087) := ⟨certify 1087 3 [2, 3, 181] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp181.down, trivial⟩⟩
private def pp1093 : PLift (Nat.Prime 1093) := ⟨certify 1093 5 [2, 2, 3, 7, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp13.down, trivial⟩⟩
private def pp1103 : PLift (Nat.Prime 1103) := ⟨certify 1103 5 [2, 19, 29] (by decide +kernel)
  ⟨pp2.down, pp19.down, pp29.down, trivial⟩⟩
private def pp1117 : PLift (Nat.Prime 1117) := ⟨certify 1117 2 [2, 2, 3, 3, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp31.down, trivial⟩⟩
private def pp1129 : PLift (Nat.Prime 1129) := ⟨certify 1129 11 [2, 2, 2, 3, 47] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp47.down, trivial⟩⟩
private def pp1151 : PLift (Nat.Prime 1151) := ⟨certify 1151 17 [2, 5, 5, 23] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp23.down, trivial⟩⟩
private def pp1171 : PLift (Nat.Prime 1171) := ⟨certify 1171 2 [2, 3, 3, 5, 13] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp13.down, trivial⟩⟩
private def pp1181 : PLift (Nat.Prime 1181) := ⟨certify 1181 7 [2, 2, 5, 59] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp59.down, trivial⟩⟩
private def pp1201 : PLift (Nat.Prime 1201) := ⟨certify 1201 11 [2, 2, 2, 2, 3, 5, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, trivial⟩⟩
private def pp1231 : PLift (Nat.Prime 1231) := ⟨certify 1231 3 [2, 3, 5, 41] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp41.down, trivial⟩⟩
private def pp1249 : PLift (Nat.Prime 1249) := ⟨certify 1249 7 [2, 2, 2, 2, 2, 3, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp13.down, trivial⟩⟩
private def pp1277 : PLift (Nat.Prime 1277) := ⟨certify 1277 2 [2, 2, 11, 29] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp11.down, pp29.down, trivial⟩⟩
private def pp1279 : PLift (Nat.Prime 1279) := ⟨certify 1279 3 [2, 3, 3, 71] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp71.down, trivial⟩⟩
private def pp1321 : PLift (Nat.Prime 1321) := ⟨certify 1321 13 [2, 2, 2, 3, 5, 11] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp11.down, trivial⟩⟩
private def pp1381 : PLift (Nat.Prime 1381) := ⟨certify 1381 2 [2, 2, 3, 5, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp23.down, trivial⟩⟩
private def pp1409 : PLift (Nat.Prime 1409) := ⟨certify 1409 3 [2, 2, 2, 2, 2, 2, 2, 11] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp11.down, trivial⟩⟩
private def pp1429 : PLift (Nat.Prime 1429) := ⟨certify 1429 6 [2, 2, 3, 7, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp17.down, trivial⟩⟩
private def pp1451 : PLift (Nat.Prime 1451) := ⟨certify 1451 2 [2, 5, 5, 29] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp29.down, trivial⟩⟩
private def pp1471 : PLift (Nat.Prime 1471) := ⟨certify 1471 6 [2, 3, 5, 7, 7] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp7.down, pp7.down, trivial⟩⟩
private def pp1597 : PLift (Nat.Prime 1597) := ⟨certify 1597 11 [2, 2, 3, 7, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp19.down, trivial⟩⟩
private def pp1601 : PLift (Nat.Prime 1601) := ⟨certify 1601 3 [2, 2, 2, 2, 2, 2, 5, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp5.down, trivial⟩⟩
private def pp1609 : PLift (Nat.Prime 1609) := ⟨certify 1609 7 [2, 2, 2, 3, 67] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp67.down, trivial⟩⟩
private def pp1613 : PLift (Nat.Prime 1613) := ⟨certify 1613 3 [2, 2, 13, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp13.down, pp31.down, trivial⟩⟩
private def pp1621 : PLift (Nat.Prime 1621) := ⟨certify 1621 2 [2, 2, 3, 3, 3, 3, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, trivial⟩⟩
private def pp1627 : PLift (Nat.Prime 1627) := ⟨certify 1627 3 [2, 3, 271] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp271.down, trivial⟩⟩
private def pp1637 : PLift (Nat.Prime 1637) := ⟨certify 1637 2 [2, 2, 409] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp409.down, trivial⟩⟩
private def pp1657 : PLift (Nat.Prime 1657) := ⟨certify 1657 11 [2, 2, 2, 3, 3, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp23.down, trivial⟩⟩
private def pp1669 : PLift (Nat.Prime 1669) := ⟨certify 1669 2 [2, 2, 3, 139] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp139.down, trivial⟩⟩
private def pp1693 : PLift (Nat.Prime 1693) := ⟨certify 1693 2 [2, 2, 3, 3, 47] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp47.down, trivial⟩⟩
private def pp1699 : PLift (Nat.Prime 1699) := ⟨certify 1699 3 [2, 3, 283] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp283.down, trivial⟩⟩
private def pp1723 : PLift (Nat.Prime 1723) := ⟨certify 1723 3 [2, 3, 7, 41] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp41.down, trivial⟩⟩
private def pp1741 : PLift (Nat.Prime 1741) := ⟨certify 1741 2 [2, 2, 3, 5, 29] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp29.down, trivial⟩⟩
private def pp1753 : PLift (Nat.Prime 1753) := ⟨certify 1753 7 [2, 2, 2, 3, 73] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp73.down, trivial⟩⟩
private def pp1783 : PLift (Nat.Prime 1783) := ⟨certify 1783 10 [2, 3, 3, 3, 3, 11] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp11.down, trivial⟩⟩
private def pp1801 : PLift (Nat.Prime 1801) := ⟨certify 1801 11 [2, 2, 2, 3, 3, 5, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp5.down, trivial⟩⟩
private def pp1861 : PLift (Nat.Prime 1861) := ⟨certify 1861 2 [2, 2, 3, 5, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp31.down, trivial⟩⟩
private def pp1871 : PLift (Nat.Prime 1871) := ⟨certify 1871 14 [2, 5, 11, 17] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp11.down, pp17.down, trivial⟩⟩
private def pp1877 : PLift (Nat.Prime 1877) := ⟨certify 1877 2 [2, 2, 7, 67] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp67.down, trivial⟩⟩
private def pp1889 : PLift (Nat.Prime 1889) := ⟨certify 1889 3 [2, 2, 2, 2, 2, 59] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp59.down, trivial⟩⟩
private def pp1931 : PLift (Nat.Prime 1931) := ⟨certify 1931 2 [2, 5, 193] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp193.down, trivial⟩⟩
private def pp2003 : PLift (Nat.Prime 2003) := ⟨certify 2003 5 [2, 7, 11, 13] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp11.down, pp13.down, trivial⟩⟩
private def pp2017 : PLift (Nat.Prime 2017) := ⟨certify 2017 5 [2, 2, 2, 2, 2, 3, 3, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp7.down, trivial⟩⟩
private def pp2029 : PLift (Nat.Prime 2029) := ⟨certify 2029 2 [2, 2, 3, 13, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp13.down, pp13.down, trivial⟩⟩
private def pp2053 : PLift (Nat.Prime 2053) := ⟨certify 2053 2 [2, 2, 3, 3, 3, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp19.down, trivial⟩⟩
private def pp347 : PLift (Nat.Prime 347) := ⟨certify 347 2 [2, 173] (by decide +kernel)
  ⟨pp2.down, pp173.down, trivial⟩⟩
private def pp2083 : PLift (Nat.Prime 2083) := ⟨certify 2083 2 [2, 3, 347] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp347.down, trivial⟩⟩
private def pp2089 : PLift (Nat.Prime 2089) := ⟨certify 2089 7 [2, 2, 2, 3, 3, 29] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp29.down, trivial⟩⟩
private def pp2113 : PLift (Nat.Prime 2113) := ⟨certify 2113 5 [2, 2, 2, 2, 2, 2, 3, 11] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp11.down, trivial⟩⟩
private def pp2141 : PLift (Nat.Prime 2141) := ⟨certify 2141 2 [2, 2, 5, 107] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp107.down, trivial⟩⟩
private def pp2143 : PLift (Nat.Prime 2143) := ⟨certify 2143 3 [2, 3, 3, 7, 17] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp17.down, trivial⟩⟩
private def pp2203 : PLift (Nat.Prime 2203) := ⟨certify 2203 5 [2, 3, 367] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp367.down, trivial⟩⟩
private def pp2221 : PLift (Nat.Prime 2221) := ⟨certify 2221 2 [2, 2, 3, 5, 37] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp37.down, trivial⟩⟩
private def pp2237 : PLift (Nat.Prime 2237) := ⟨certify 2237 2 [2, 2, 13, 43] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp13.down, pp43.down, trivial⟩⟩
private def pp2239 : PLift (Nat.Prime 2239) := ⟨certify 2239 3 [2, 3, 373] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp373.down, trivial⟩⟩
private def pp2251 : PLift (Nat.Prime 2251) := ⟨certify 2251 7 [2, 3, 3, 5, 5, 5] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp5.down, pp5.down, trivial⟩⟩
private def pp2269 : PLift (Nat.Prime 2269) := ⟨certify 2269 2 [2, 2, 3, 3, 3, 3, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp7.down, trivial⟩⟩
private def pp2281 : PLift (Nat.Prime 2281) := ⟨certify 2281 7 [2, 2, 2, 3, 5, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp19.down, trivial⟩⟩
private def pp2311 : PLift (Nat.Prime 2311) := ⟨certify 2311 3 [2, 3, 5, 7, 11] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp7.down, pp11.down, trivial⟩⟩
private def pp2383 : PLift (Nat.Prime 2383) := ⟨certify 2383 5 [2, 3, 397] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp397.down, trivial⟩⟩
private def pp2389 : PLift (Nat.Prime 2389) := ⟨certify 2389 2 [2, 2, 3, 199] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp199.down, trivial⟩⟩
private def pp2393 : PLift (Nat.Prime 2393) := ⟨certify 2393 3 [2, 2, 2, 13, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp13.down, pp23.down, trivial⟩⟩
private def pp2467 : PLift (Nat.Prime 2467) := ⟨certify 2467 2 [2, 3, 3, 137] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp137.down, trivial⟩⟩
private def pp2521 : PLift (Nat.Prime 2521) := ⟨certify 2521 17 [2, 2, 2, 3, 3, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, trivial⟩⟩
private def pp2539 : PLift (Nat.Prime 2539) := ⟨certify 2539 2 [2, 3, 3, 3, 47] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp47.down, trivial⟩⟩
private def pp2557 : PLift (Nat.Prime 2557) := ⟨certify 2557 2 [2, 2, 3, 3, 71] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp71.down, trivial⟩⟩
private def pp2617 : PLift (Nat.Prime 2617) := ⟨certify 2617 5 [2, 2, 2, 3, 109] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp109.down, trivial⟩⟩
private def pp2657 : PLift (Nat.Prime 2657) := ⟨certify 2657 3 [2, 2, 2, 2, 2, 83] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp83.down, trivial⟩⟩
private def pp2731 : PLift (Nat.Prime 2731) := ⟨certify 2731 3 [2, 3, 5, 7, 13] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp7.down, pp13.down, trivial⟩⟩
private def pp2749 : PLift (Nat.Prime 2749) := ⟨certify 2749 6 [2, 2, 3, 229] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp229.down, trivial⟩⟩
private def pp2789 : PLift (Nat.Prime 2789) := ⟨certify 2789 2 [2, 2, 17, 41] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp17.down, pp41.down, trivial⟩⟩
private def pp2791 : PLift (Nat.Prime 2791) := ⟨certify 2791 6 [2, 3, 3, 5, 31] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp31.down, trivial⟩⟩
private def pp2801 : PLift (Nat.Prime 2801) := ⟨certify 2801 3 [2, 2, 2, 2, 5, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp5.down, pp7.down, trivial⟩⟩
private def pp2857 : PLift (Nat.Prime 2857) := ⟨certify 2857 11 [2, 2, 2, 3, 7, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, pp17.down, trivial⟩⟩
private def pp1499 : PLift (Nat.Prime 1499) := ⟨certify 1499 2 [2, 7, 107] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp107.down, trivial⟩⟩
private def pp2999 : PLift (Nat.Prime 2999) := ⟨certify 2999 17 [2, 1499] (by decide +kernel)
  ⟨pp2.down, pp1499.down, trivial⟩⟩
private def pp3037 : PLift (Nat.Prime 3037) := ⟨certify 3037 2 [2, 2, 3, 11, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp11.down, pp23.down, trivial⟩⟩
private def pp3079 : PLift (Nat.Prime 3079) := ⟨certify 3079 6 [2, 3, 3, 3, 3, 19] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp19.down, trivial⟩⟩
private def pp3121 : PLift (Nat.Prime 3121) := ⟨certify 3121 7 [2, 2, 2, 2, 3, 5, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp13.down, trivial⟩⟩
private def pp3137 : PLift (Nat.Prime 3137) := ⟨certify 3137 3 [2, 2, 2, 2, 2, 2, 7, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp7.down, pp7.down, trivial⟩⟩
private def pp3169 : PLift (Nat.Prime 3169) := ⟨certify 3169 7 [2, 2, 2, 2, 2, 3, 3, 11] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp11.down, trivial⟩⟩
private def pp3221 : PLift (Nat.Prime 3221) := ⟨certify 3221 10 [2, 2, 5, 7, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp7.down, pp23.down, trivial⟩⟩
private def pp3271 : PLift (Nat.Prime 3271) := ⟨certify 3271 3 [2, 3, 5, 109] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp109.down, trivial⟩⟩
private def pp3301 : PLift (Nat.Prime 3301) := ⟨certify 3301 6 [2, 2, 3, 5, 5, 11] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp11.down, trivial⟩⟩
private def pp3389 : PLift (Nat.Prime 3389) := ⟨certify 3389 3 [2, 2, 7, 11, 11] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp11.down, pp11.down, trivial⟩⟩
private def pp3449 : PLift (Nat.Prime 3449) := ⟨certify 3449 3 [2, 2, 2, 431] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp431.down, trivial⟩⟩
private def pp3457 : PLift (Nat.Prime 3457) := ⟨certify 3457 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, trivial⟩⟩
private def pp3463 : PLift (Nat.Prime 3463) := ⟨certify 3463 3 [2, 3, 577] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp577.down, trivial⟩⟩
private def pp3541 : PLift (Nat.Prime 3541) := ⟨certify 3541 7 [2, 2, 3, 5, 59] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp59.down, trivial⟩⟩
private def pp3571 : PLift (Nat.Prime 3571) := ⟨certify 3571 2 [2, 3, 5, 7, 17] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp7.down, pp17.down, trivial⟩⟩
private def pp3637 : PLift (Nat.Prime 3637) := ⟨certify 3637 2 [2, 2, 3, 3, 101] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp101.down, trivial⟩⟩
private def pp3673 : PLift (Nat.Prime 3673) := ⟨certify 3673 5 [2, 2, 2, 3, 3, 3, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp17.down, trivial⟩⟩
private def pp479 : PLift (Nat.Prime 479) := ⟨certify 479 13 [2, 239] (by decide +kernel)
  ⟨pp2.down, pp239.down, trivial⟩⟩
private def pp3833 : PLift (Nat.Prime 3833) := ⟨certify 3833 3 [2, 2, 2, 479] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp479.down, trivial⟩⟩
private def pp3851 : PLift (Nat.Prime 3851) := ⟨certify 3851 2 [2, 5, 5, 7, 11] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp7.down, pp11.down, trivial⟩⟩
private def pp3881 : PLift (Nat.Prime 3881) := ⟨certify 3881 13 [2, 2, 2, 5, 97] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp97.down, trivial⟩⟩
private def pp3931 : PLift (Nat.Prime 3931) := ⟨certify 3931 2 [2, 3, 5, 131] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp131.down, trivial⟩⟩
private def pp4021 : PLift (Nat.Prime 4021) := ⟨certify 4021 2 [2, 2, 3, 5, 67] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp67.down, trivial⟩⟩
private def pp4049 : PLift (Nat.Prime 4049) := ⟨certify 4049 3 [2, 2, 2, 2, 11, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp11.down, pp23.down, trivial⟩⟩
private def pp4051 : PLift (Nat.Prime 4051) := ⟨certify 4051 10 [2, 3, 3, 3, 3, 5, 5] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, pp5.down, trivial⟩⟩
private def pp4111 : PLift (Nat.Prime 4111) := ⟨certify 4111 12 [2, 3, 5, 137] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp137.down, trivial⟩⟩
private def pp1033 : PLift (Nat.Prime 1033) := ⟨certify 1033 5 [2, 2, 2, 3, 43] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp43.down, trivial⟩⟩
private def pp4133 : PLift (Nat.Prime 4133) := ⟨certify 4133 2 [2, 2, 1033] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp1033.down, trivial⟩⟩
private def pp4219 : PLift (Nat.Prime 4219) := ⟨certify 4219 2 [2, 3, 19, 37] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp19.down, pp37.down, trivial⟩⟩
private def pp4231 : PLift (Nat.Prime 4231) := ⟨certify 4231 3 [2, 3, 3, 5, 47] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp47.down, trivial⟩⟩
private def pp4271 : PLift (Nat.Prime 4271) := ⟨certify 4271 7 [2, 5, 7, 61] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp61.down, trivial⟩⟩
private def pp4423 : PLift (Nat.Prime 4423) := ⟨certify 4423 3 [2, 3, 11, 67] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp11.down, pp67.down, trivial⟩⟩
private def pp4481 : PLift (Nat.Prime 4481) := ⟨certify 4481 3 [2, 2, 2, 2, 2, 2, 2, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp7.down, trivial⟩⟩
private def pp4561 : PLift (Nat.Prime 4561) := ⟨certify 4561 11 [2, 2, 2, 2, 3, 5, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp19.down, trivial⟩⟩
private def pp4591 : PLift (Nat.Prime 4591) := ⟨certify 4591 11 [2, 3, 3, 3, 5, 17] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp17.down, trivial⟩⟩
private def pp4603 : PLift (Nat.Prime 4603) := ⟨certify 4603 2 [2, 3, 13, 59] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp13.down, pp59.down, trivial⟩⟩
private def pp4639 : PLift (Nat.Prime 4639) := ⟨certify 4639 3 [2, 3, 773] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp773.down, trivial⟩⟩
private def pp4733 : PLift (Nat.Prime 4733) := ⟨certify 4733 5 [2, 2, 7, 13, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp13.down, pp13.down, trivial⟩⟩
private def pp4861 : PLift (Nat.Prime 4861) := ⟨certify 4861 11 [2, 2, 3, 3, 3, 3, 3, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, trivial⟩⟩
private def pp4909 : PLift (Nat.Prime 4909) := ⟨certify 4909 6 [2, 2, 3, 409] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp409.down, trivial⟩⟩
private def pp4933 : PLift (Nat.Prime 4933) := ⟨certify 4933 2 [2, 2, 3, 3, 137] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp137.down, trivial⟩⟩
private def pp4987 : PLift (Nat.Prime 4987) := ⟨certify 4987 2 [2, 3, 3, 277] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp277.down, trivial⟩⟩
private def pp5101 : PLift (Nat.Prime 5101) := ⟨certify 5101 6 [2, 2, 3, 5, 5, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp17.down, trivial⟩⟩
private def pp5107 : PLift (Nat.Prime 5107) := ⟨certify 5107 2 [2, 3, 23, 37] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp23.down, pp37.down, trivial⟩⟩
private def pp5113 : PLift (Nat.Prime 5113) := ⟨certify 5113 19 [2, 2, 2, 3, 3, 71] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp71.down, trivial⟩⟩
private def pp5167 : PLift (Nat.Prime 5167) := ⟨certify 5167 6 [2, 3, 3, 7, 41] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp41.down, trivial⟩⟩
private def pp5231 : PLift (Nat.Prime 5231) := ⟨certify 5231 7 [2, 5, 523] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp523.down, trivial⟩⟩
private def pp5233 : PLift (Nat.Prime 5233) := ⟨certify 5233 10 [2, 2, 2, 2, 3, 109] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp109.down, trivial⟩⟩
private def pp5419 : PLift (Nat.Prime 5419) := ⟨certify 5419 3 [2, 3, 3, 7, 43] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp43.down, trivial⟩⟩
private def pp5581 : PLift (Nat.Prime 5581) := ⟨certify 5581 6 [2, 2, 3, 3, 5, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp31.down, trivial⟩⟩
private def pp5749 : PLift (Nat.Prime 5749) := ⟨certify 5749 2 [2, 2, 3, 479] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp479.down, trivial⟩⟩
private def pp5839 : PLift (Nat.Prime 5839) := ⟨certify 5839 6 [2, 3, 7, 139] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp139.down, trivial⟩⟩
private def pp6029 : PLift (Nat.Prime 6029) := ⟨certify 6029 2 [2, 2, 11, 137] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp11.down, pp137.down, trivial⟩⟩
private def pp6053 : PLift (Nat.Prime 6053) := ⟨certify 6053 2 [2, 2, 17, 89] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp17.down, pp89.down, trivial⟩⟩
private def pp6091 : PLift (Nat.Prime 6091) := ⟨certify 6091 7 [2, 3, 5, 7, 29] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp7.down, pp29.down, trivial⟩⟩
private def pp6143 : PLift (Nat.Prime 6143) := ⟨certify 6143 5 [2, 37, 83] (by decide +kernel)
  ⟨pp2.down, pp37.down, pp83.down, trivial⟩⟩
private def pp6163 : PLift (Nat.Prime 6163) := ⟨certify 6163 3 [2, 3, 13, 79] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp13.down, pp79.down, trivial⟩⟩
private def pp6211 : PLift (Nat.Prime 6211) := ⟨certify 6211 2 [2, 3, 3, 3, 5, 23] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp23.down, trivial⟩⟩
private def pp6481 : PLift (Nat.Prime 6481) := ⟨certify 6481 7 [2, 2, 2, 2, 3, 3, 3, 3, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, trivial⟩⟩
private def pp6529 : PLift (Nat.Prime 6529) := ⟨certify 6529 7 [2, 2, 2, 2, 2, 2, 2, 3, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp17.down, trivial⟩⟩
private def pp569 : PLift (Nat.Prime 569) := ⟨certify 569 3 [2, 2, 2, 71] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp71.down, trivial⟩⟩
private def pp6829 : PLift (Nat.Prime 6829) := ⟨certify 6829 2 [2, 2, 3, 569] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp569.down, trivial⟩⟩
private def pp7027 : PLift (Nat.Prime 7027) := ⟨certify 7027 2 [2, 3, 1171] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp1171.down, trivial⟩⟩
private def pp7207 : PLift (Nat.Prime 7207) := ⟨certify 7207 3 [2, 3, 1201] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp1201.down, trivial⟩⟩
private def pp7321 : PLift (Nat.Prime 7321) := ⟨certify 7321 7 [2, 2, 2, 3, 5, 61] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp61.down, trivial⟩⟩
private def pp7489 : PLift (Nat.Prime 7489) := ⟨certify 7489 7 [2, 2, 2, 2, 2, 2, 3, 3, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp13.down, trivial⟩⟩
private def pp7549 : PLift (Nat.Prime 7549) := ⟨certify 7549 2 [2, 2, 3, 17, 37] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp17.down, pp37.down, trivial⟩⟩
private def pp641 : PLift (Nat.Prime 641) := ⟨certify 641 3 [2, 2, 2, 2, 2, 2, 2, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, trivial⟩⟩
private def pp1283 : PLift (Nat.Prime 1283) := ⟨certify 1283 2 [2, 641] (by decide +kernel)
  ⟨pp2.down, pp641.down, trivial⟩⟩
private def pp7699 : PLift (Nat.Prime 7699) := ⟨certify 7699 3 [2, 3, 1283] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp1283.down, trivial⟩⟩
private def pp7789 : PLift (Nat.Prime 7789) := ⟨certify 7789 2 [2, 2, 3, 11, 59] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp11.down, pp59.down, trivial⟩⟩
private def pp7793 : PLift (Nat.Prime 7793) := ⟨certify 7793 3 [2, 2, 2, 2, 487] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp487.down, trivial⟩⟩
private def pp7867 : PLift (Nat.Prime 7867) := ⟨certify 7867 3 [2, 3, 3, 19, 23] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp19.down, pp23.down, trivial⟩⟩
private def pp8009 : PLift (Nat.Prime 8009) := ⟨certify 8009 3 [2, 2, 2, 7, 11, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp7.down, pp11.down, pp13.down, trivial⟩⟩
private def pp8011 : PLift (Nat.Prime 8011) := ⟨certify 8011 14 [2, 3, 3, 5, 89] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp89.down, trivial⟩⟩
private def pp8101 : PLift (Nat.Prime 8101) := ⟨certify 8101 6 [2, 2, 3, 3, 3, 3, 5, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, pp5.down, trivial⟩⟩
private def pp8191 : PLift (Nat.Prime 8191) := ⟨certify 8191 17 [2, 3, 3, 5, 7, 13] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp13.down, trivial⟩⟩
private def pp8209 : PLift (Nat.Prime 8209) := ⟨certify 8209 7 [2, 2, 2, 2, 3, 3, 3, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp19.down, trivial⟩⟩
private def pp8269 : PLift (Nat.Prime 8269) := ⟨certify 8269 2 [2, 2, 3, 13, 53] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp13.down, pp53.down, trivial⟩⟩
private def pp8389 : PLift (Nat.Prime 8389) := ⟨certify 8389 6 [2, 2, 3, 3, 233] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp233.down, trivial⟩⟩
private def pp8527 : PLift (Nat.Prime 8527) := ⟨certify 8527 5 [2, 3, 7, 7, 29] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp7.down, pp29.down, trivial⟩⟩
private def pp8647 : PLift (Nat.Prime 8647) := ⟨certify 8647 3 [2, 3, 11, 131] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp11.down, pp131.down, trivial⟩⟩
private def pp1453 : PLift (Nat.Prime 1453) := ⟨certify 1453 2 [2, 2, 3, 11, 11] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp11.down, pp11.down, trivial⟩⟩
private def pp8719 : PLift (Nat.Prime 8719) := ⟨certify 8719 3 [2, 3, 1453] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp1453.down, trivial⟩⟩
private def pp8951 : PLift (Nat.Prime 8951) := ⟨certify 8951 13 [2, 5, 5, 179] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp179.down, trivial⟩⟩
private def pp9137 : PLift (Nat.Prime 9137) := ⟨certify 9137 3 [2, 2, 2, 2, 571] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp571.down, trivial⟩⟩
private def pp9161 : PLift (Nat.Prime 9161) := ⟨certify 9161 3 [2, 2, 2, 5, 229] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp229.down, trivial⟩⟩
private def pp9181 : PLift (Nat.Prime 9181) := ⟨certify 9181 2 [2, 2, 3, 3, 3, 5, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp17.down, trivial⟩⟩
private def pp9277 : PLift (Nat.Prime 9277) := ⟨certify 9277 5 [2, 2, 3, 773] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp773.down, trivial⟩⟩
private def pp9439 : PLift (Nat.Prime 9439) := ⟨certify 9439 22 [2, 3, 11, 11, 13] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp11.down, pp11.down, pp13.down, trivial⟩⟩
private def pp9661 : PLift (Nat.Prime 9661) := ⟨certify 9661 2 [2, 2, 3, 5, 7, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp23.down, trivial⟩⟩
private def pp9721 : PLift (Nat.Prime 9721) := ⟨certify 9721 7 [2, 2, 2, 3, 3, 3, 3, 3, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, trivial⟩⟩
private def pp4871 : PLift (Nat.Prime 4871) := ⟨certify 4871 11 [2, 5, 487] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp487.down, trivial⟩⟩
private def pp9743 : PLift (Nat.Prime 9743) := ⟨certify 9743 5 [2, 4871] (by decide +kernel)
  ⟨pp2.down, pp4871.down, trivial⟩⟩
private def pp10037 : PLift (Nat.Prime 10037) := ⟨certify 10037 2 [2, 2, 13, 193] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp13.down, pp193.down, trivial⟩⟩
private def pp10039 : PLift (Nat.Prime 10039) := ⟨certify 10039 3 [2, 3, 7, 239] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp239.down, trivial⟩⟩
private def pp10193 : PLift (Nat.Prime 10193) := ⟨certify 10193 3 [2, 2, 2, 2, 7, 7, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp7.down, pp7.down, pp13.down, trivial⟩⟩
private def pp10243 : PLift (Nat.Prime 10243) := ⟨certify 10243 7 [2, 3, 3, 569] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp569.down, trivial⟩⟩
private def pp10301 : PLift (Nat.Prime 10301) := ⟨certify 10301 2 [2, 2, 5, 5, 103] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp5.down, pp103.down, trivial⟩⟩
private def pp10303 : PLift (Nat.Prime 10303) := ⟨certify 10303 3 [2, 3, 17, 101] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp17.down, pp101.down, trivial⟩⟩
private def pp1289 : PLift (Nat.Prime 1289) := ⟨certify 1289 6 [2, 2, 2, 7, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp7.down, pp23.down, trivial⟩⟩
private def pp10313 : PLift (Nat.Prime 10313) := ⟨certify 10313 3 [2, 2, 2, 1289] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp1289.down, trivial⟩⟩
private def pp10529 : PLift (Nat.Prime 10529) := ⟨certify 10529 3 [2, 2, 2, 2, 2, 7, 47] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp7.down, pp47.down, trivial⟩⟩
private def pp10753 : PLift (Nat.Prime 10753) := ⟨certify 10753 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, trivial⟩⟩
private def pp10847 : PLift (Nat.Prime 10847) := ⟨certify 10847 5 [2, 11, 17, 29] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp17.down, pp29.down, trivial⟩⟩
private def pp11093 : PLift (Nat.Prime 11093) := ⟨certify 11093 2 [2, 2, 47, 59] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp47.down, pp59.down, trivial⟩⟩
private def pp11119 : PLift (Nat.Prime 11119) := ⟨certify 11119 3 [2, 3, 17, 109] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp17.down, pp109.down, trivial⟩⟩
private def pp11503 : PLift (Nat.Prime 11503) := ⟨certify 11503 3 [2, 3, 3, 3, 3, 71] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp71.down, trivial⟩⟩
private def pp5903 : PLift (Nat.Prime 5903) := ⟨certify 5903 5 [2, 13, 227] (by decide +kernel)
  ⟨pp2.down, pp13.down, pp227.down, trivial⟩⟩
private def pp11807 : PLift (Nat.Prime 11807) := ⟨certify 11807 5 [2, 5903] (by decide +kernel)
  ⟨pp2.down, pp5903.down, trivial⟩⟩
private def pp11833 : PLift (Nat.Prime 11833) := ⟨certify 11833 5 [2, 2, 2, 3, 17, 29] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp17.down, pp29.down, trivial⟩⟩
private def pp11939 : PLift (Nat.Prime 11939) := ⟨certify 11939 2 [2, 47, 127] (by decide +kernel)
  ⟨pp2.down, pp47.down, pp127.down, trivial⟩⟩
private def pp6113 : PLift (Nat.Prime 6113) := ⟨certify 6113 3 [2, 2, 2, 2, 2, 191] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp191.down, trivial⟩⟩
private def pp12227 : PLift (Nat.Prime 12227) := ⟨certify 12227 2 [2, 6113] (by decide +kernel)
  ⟨pp2.down, pp6113.down, trivial⟩⟩
private def pp13001 : PLift (Nat.Prime 13001) := ⟨certify 13001 3 [2, 2, 2, 5, 5, 5, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp5.down, pp5.down, pp13.down, trivial⟩⟩
private def pp13267 : PLift (Nat.Prime 13267) := ⟨certify 13267 3 [2, 3, 3, 11, 67] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp11.down, pp67.down, trivial⟩⟩
private def pp13421 : PLift (Nat.Prime 13421) := ⟨certify 13421 10 [2, 2, 5, 11, 61] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp11.down, pp61.down, trivial⟩⟩
private def pp13441 : PLift (Nat.Prime 13441) := ⟨certify 13441 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, trivial⟩⟩
private def pp13469 : PLift (Nat.Prime 13469) := ⟨certify 13469 2 [2, 2, 7, 13, 37] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp13.down, pp37.down, trivial⟩⟩
private def pp13537 : PLift (Nat.Prime 13537) := ⟨certify 13537 7 [2, 2, 2, 2, 2, 3, 3, 47] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp47.down, trivial⟩⟩
private def pp13931 : PLift (Nat.Prime 13931) := ⟨certify 13931 2 [2, 5, 7, 199] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp199.down, trivial⟩⟩
private def pp13963 : PLift (Nat.Prime 13963) := ⟨certify 13963 3 [2, 3, 13, 179] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp13.down, pp179.down, trivial⟩⟩
private def pp2333 : PLift (Nat.Prime 2333) := ⟨certify 2333 2 [2, 2, 11, 53] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp11.down, pp53.down, trivial⟩⟩
private def pp13999 : PLift (Nat.Prime 13999) := ⟨certify 13999 3 [2, 3, 2333] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp2333.down, trivial⟩⟩
private def pp14029 : PLift (Nat.Prime 14029) := ⟨certify 14029 6 [2, 2, 3, 7, 167] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp167.down, trivial⟩⟩
private def pp2347 : PLift (Nat.Prime 2347) := ⟨certify 2347 3 [2, 3, 17, 23] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp17.down, pp23.down, trivial⟩⟩
private def pp14083 : PLift (Nat.Prime 14083) := ⟨certify 14083 3 [2, 3, 2347] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp2347.down, trivial⟩⟩
private def pp14197 : PLift (Nat.Prime 14197) := ⟨certify 14197 11 [2, 2, 3, 7, 13, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp13.down, pp13.down, trivial⟩⟩
private def pp14281 : PLift (Nat.Prime 14281) := ⟨certify 14281 19 [2, 2, 2, 3, 5, 7, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp17.down, trivial⟩⟩
private def pp14401 : PLift (Nat.Prime 14401) := ⟨certify 14401 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp5.down, trivial⟩⟩
private def pp14621 : PLift (Nat.Prime 14621) := ⟨certify 14621 2 [2, 2, 5, 17, 43] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp17.down, pp43.down, trivial⟩⟩
private def pp14713 : PLift (Nat.Prime 14713) := ⟨certify 14713 5 [2, 2, 2, 3, 613] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp613.down, trivial⟩⟩
private def pp15241 : PLift (Nat.Prime 15241) := ⟨certify 15241 11 [2, 2, 2, 3, 5, 127] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp127.down, trivial⟩⟩
private def pp15733 : PLift (Nat.Prime 15733) := ⟨certify 15733 6 [2, 2, 3, 3, 19, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp19.down, pp23.down, trivial⟩⟩
private def pp15797 : PLift (Nat.Prime 15797) := ⟨certify 15797 2 [2, 2, 11, 359] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp11.down, pp359.down, trivial⟩⟩
private def pp15901 : PLift (Nat.Prime 15901) := ⟨certify 15901 10 [2, 2, 3, 5, 5, 53] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp53.down, trivial⟩⟩
private def pp16381 : PLift (Nat.Prime 16381) := ⟨certify 16381 2 [2, 2, 3, 3, 5, 7, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp13.down, trivial⟩⟩
private def pp16493 : PLift (Nat.Prime 16493) := ⟨certify 16493 2 [2, 2, 7, 19, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp19.down, pp31.down, trivial⟩⟩
private def pp16561 : PLift (Nat.Prime 16561) := ⟨certify 16561 7 [2, 2, 2, 2, 3, 3, 5, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp23.down, trivial⟩⟩
private def pp17293 : PLift (Nat.Prime 17293) := ⟨certify 17293 7 [2, 2, 3, 11, 131] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp11.down, pp131.down, trivial⟩⟩
private def pp17351 : PLift (Nat.Prime 17351) := ⟨certify 17351 11 [2, 5, 5, 347] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp347.down, trivial⟩⟩
private def pp17431 : PLift (Nat.Prime 17431) := ⟨certify 17431 3 [2, 3, 5, 7, 83] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp7.down, pp83.down, trivial⟩⟩
private def pp17707 : PLift (Nat.Prime 17707) := ⟨certify 17707 3 [2, 3, 13, 227] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp13.down, pp227.down, trivial⟩⟩
private def pp17839 : PLift (Nat.Prime 17839) := ⟨certify 17839 6 [2, 3, 3, 991] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp991.down, trivial⟩⟩
private def pp17923 : PLift (Nat.Prime 17923) := ⟨certify 17923 2 [2, 3, 29, 103] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp29.down, pp103.down, trivial⟩⟩
private def pp18041 : PLift (Nat.Prime 18041) := ⟨certify 18041 3 [2, 2, 2, 5, 11, 41] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp11.down, pp41.down, trivial⟩⟩
private def pp18749 : PLift (Nat.Prime 18749) := ⟨certify 18749 2 [2, 2, 43, 109] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp43.down, pp109.down, trivial⟩⟩
private def pp18797 : PLift (Nat.Prime 18797) := ⟨certify 18797 3 [2, 2, 37, 127] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp37.down, pp127.down, trivial⟩⟩
private def pp19121 : PLift (Nat.Prime 19121) := ⟨certify 19121 6 [2, 2, 2, 2, 5, 239] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp239.down, trivial⟩⟩
private def pp19301 : PLift (Nat.Prime 19301) := ⟨certify 19301 2 [2, 2, 5, 5, 193] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp5.down, pp193.down, trivial⟩⟩
private def pp19441 : PLift (Nat.Prime 19441) := ⟨certify 19441 13 [2, 2, 2, 2, 3, 3, 3, 3, 3, 5] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, trivial⟩⟩
private def pp19501 : PLift (Nat.Prime 19501) := ⟨certify 19501 2 [2, 2, 3, 5, 5, 5, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp5.down, pp13.down, trivial⟩⟩
private def pp19531 : PLift (Nat.Prime 19531) := ⟨certify 19531 13 [2, 3, 3, 5, 7, 31] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp31.down, trivial⟩⟩
private def pp20809 : PLift (Nat.Prime 20809) := ⟨certify 20809 7 [2, 2, 2, 3, 3, 17, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp17.down, pp17.down, trivial⟩⟩
private def pp21491 : PLift (Nat.Prime 21491) := ⟨certify 21491 2 [2, 5, 7, 307] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp307.down, trivial⟩⟩
private def pp3631 : PLift (Nat.Prime 3631) := ⟨certify 3631 15 [2, 3, 5, 11, 11] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp11.down, pp11.down, trivial⟩⟩
private def pp21787 : PLift (Nat.Prime 21787) := ⟨certify 21787 23 [2, 3, 3631] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3631.down, trivial⟩⟩
private def pp1091 : PLift (Nat.Prime 1091) := ⟨certify 1091 2 [2, 5, 109] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp109.down, trivial⟩⟩
private def pp21821 : PLift (Nat.Prime 21821) := ⟨certify 21821 2 [2, 2, 5, 1091] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp1091.down, trivial⟩⟩
private def pp22651 : PLift (Nat.Prime 22651) := ⟨certify 22651 3 [2, 3, 5, 5, 151] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp151.down, trivial⟩⟩
private def pp23029 : PLift (Nat.Prime 23029) := ⟨certify 23029 2 [2, 2, 3, 19, 101] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp19.down, pp101.down, trivial⟩⟩
private def pp23071 : PLift (Nat.Prime 23071) := ⟨certify 23071 3 [2, 3, 5, 769] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp769.down, trivial⟩⟩
private def pp23311 : PLift (Nat.Prime 23311) := ⟨certify 23311 3 [2, 3, 3, 5, 7, 37] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp37.down, trivial⟩⟩
private def pp23893 : PLift (Nat.Prime 23893) := ⟨certify 23893 5 [2, 2, 3, 11, 181] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp11.down, pp181.down, trivial⟩⟩
private def pp24061 : PLift (Nat.Prime 24061) := ⟨certify 24061 10 [2, 2, 3, 5, 401] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp401.down, trivial⟩⟩
private def pp24571 : PLift (Nat.Prime 24571) := ⟨certify 24571 7 [2, 3, 3, 3, 5, 7, 13] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp7.down, pp13.down, trivial⟩⟩
private def pp24847 : PLift (Nat.Prime 24847) := ⟨certify 24847 3 [2, 3, 41, 101] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp41.down, pp101.down, trivial⟩⟩
private def pp24889 : PLift (Nat.Prime 24889) := ⟨certify 24889 11 [2, 2, 2, 3, 17, 61] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp17.down, pp61.down, trivial⟩⟩
private def pp4153 : PLift (Nat.Prime 4153) := ⟨certify 4153 5 [2, 2, 2, 3, 173] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp173.down, trivial⟩⟩
private def pp24919 : PLift (Nat.Prime 24919) := ⟨certify 24919 3 [2, 3, 4153] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp4153.down, trivial⟩⟩
private def pp26839 : PLift (Nat.Prime 26839) := ⟨certify 26839 3 [2, 3, 3, 3, 7, 71] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp7.down, pp71.down, trivial⟩⟩
private def pp26881 : PLift (Nat.Prime 26881) := ⟨certify 26881 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, trivial⟩⟩
private def pp26893 : PLift (Nat.Prime 26893) := ⟨certify 26893 5 [2, 2, 3, 3, 3, 3, 83] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp83.down, trivial⟩⟩
private def pp28057 : PLift (Nat.Prime 28057) := ⟨certify 28057 5 [2, 2, 2, 3, 7, 167] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, pp167.down, trivial⟩⟩
private def pp28393 : PLift (Nat.Prime 28393) := ⟨certify 28393 15 [2, 2, 2, 3, 7, 13, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, pp13.down, pp13.down, trivial⟩⟩
private def pp28729 : PLift (Nat.Prime 28729) := ⟨certify 28729 22 [2, 2, 2, 3, 3, 3, 7, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp7.down, pp19.down, trivial⟩⟩
private def pp2423 : PLift (Nat.Prime 2423) := ⟨certify 2423 5 [2, 7, 173] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp173.down, trivial⟩⟩
private def pp29077 : PLift (Nat.Prime 29077) := ⟨certify 29077 2 [2, 2, 3, 2423] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp2423.down, trivial⟩⟩
private def pp29611 : PLift (Nat.Prime 29611) := ⟨certify 29611 3 [2, 3, 3, 5, 7, 47] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp47.down, trivial⟩⟩
private def pp29921 : PLift (Nat.Prime 29921) := ⟨certify 29921 3 [2, 2, 2, 2, 2, 5, 11, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp11.down, pp17.down, trivial⟩⟩
private def pp29989 : PLift (Nat.Prime 29989) := ⟨certify 29989 2 [2, 2, 3, 3, 7, 7, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp7.down, pp7.down, pp17.down, trivial⟩⟩
private def pp30103 : PLift (Nat.Prime 30103) := ⟨certify 30103 3 [2, 3, 29, 173] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp29.down, pp173.down, trivial⟩⟩
private def pp30841 : PLift (Nat.Prime 30841) := ⟨certify 30841 7 [2, 2, 2, 3, 5, 257] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp257.down, trivial⟩⟩
private def pp30941 : PLift (Nat.Prime 30941) := ⟨certify 30941 2 [2, 2, 5, 7, 13, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp7.down, pp13.down, pp17.down, trivial⟩⟩
private def pp31051 : PLift (Nat.Prime 31051) := ⟨certify 31051 11 [2, 3, 3, 3, 5, 5, 23] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp5.down, pp23.down, trivial⟩⟩
private def pp31649 : PLift (Nat.Prime 31649) := ⟨certify 31649 3 [2, 2, 2, 2, 2, 23, 43] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp23.down, pp43.down, trivial⟩⟩
private def pp32611 : PLift (Nat.Prime 32611) := ⟨certify 32611 3 [2, 3, 5, 1087] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp1087.down, trivial⟩⟩
private def pp34511 : PLift (Nat.Prime 34511) := ⟨certify 34511 7 [2, 5, 7, 17, 29] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp17.down, pp29.down, trivial⟩⟩
private def pp35911 : PLift (Nat.Prime 35911) := ⟨certify 35911 12 [2, 3, 3, 3, 5, 7, 19] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp7.down, pp19.down, trivial⟩⟩
private def pp36389 : PLift (Nat.Prime 36389) := ⟨certify 36389 3 [2, 2, 11, 827] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp11.down, pp827.down, trivial⟩⟩
private def pp36721 : PLift (Nat.Prime 36721) := ⟨certify 36721 37 [2, 2, 2, 2, 3, 3, 3, 5, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp17.down, trivial⟩⟩
private def pp36809 : PLift (Nat.Prime 36809) := ⟨certify 36809 3 [2, 2, 2, 43, 107] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp43.down, pp107.down, trivial⟩⟩
private def pp37861 : PLift (Nat.Prime 37861) := ⟨certify 37861 2 [2, 2, 3, 5, 631] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp631.down, trivial⟩⟩
private def pp38069 : PLift (Nat.Prime 38069) := ⟨certify 38069 2 [2, 2, 31, 307] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp31.down, pp307.down, trivial⟩⟩
private def pp38971 : PLift (Nat.Prime 38971) := ⟨certify 38971 2 [2, 3, 3, 5, 433] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp433.down, trivial⟩⟩
private def pp39157 : PLift (Nat.Prime 39157) := ⟨certify 39157 6 [2, 2, 3, 13, 251] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp13.down, pp251.down, trivial⟩⟩
private def pp40771 : PLift (Nat.Prime 40771) := ⟨certify 40771 10 [2, 3, 3, 3, 5, 151] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp151.down, trivial⟩⟩
private def pp41203 : PLift (Nat.Prime 41203) := ⟨certify 41203 3 [2, 3, 3, 3, 7, 109] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp7.down, pp109.down, trivial⟩⟩
private def pp41617 : PLift (Nat.Prime 41617) := ⟨certify 41617 5 [2, 2, 2, 2, 3, 3, 17, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp17.down, pp17.down, trivial⟩⟩
private def pp41761 : PLift (Nat.Prime 41761) := ⟨certify 41761 19 [2, 2, 2, 2, 2, 3, 3, 5, 29] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp29.down, trivial⟩⟩
private def pp42073 : PLift (Nat.Prime 42073) := ⟨certify 42073 5 [2, 2, 2, 3, 1753] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp1753.down, trivial⟩⟩
private def pp43609 : PLift (Nat.Prime 43609) := ⟨certify 43609 14 [2, 2, 2, 3, 23, 79] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp23.down, pp79.down, trivial⟩⟩
private def pp43649 : PLift (Nat.Prime 43649) := ⟨certify 43649 3 [2, 2, 2, 2, 2, 2, 2, 11, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp11.down, pp31.down, trivial⟩⟩
private def pp43691 : PLift (Nat.Prime 43691) := ⟨certify 43691 6 [2, 5, 17, 257] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp17.down, pp257.down, trivial⟩⟩
private def pp44041 : PLift (Nat.Prime 44041) := ⟨certify 44041 11 [2, 2, 2, 3, 5, 367] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp367.down, trivial⟩⟩
private def pp44371 : PLift (Nat.Prime 44371) := ⟨certify 44371 2 [2, 3, 3, 5, 17, 29] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp17.down, pp29.down, trivial⟩⟩
private def pp45319 : PLift (Nat.Prime 45319) := ⟨certify 45319 3 [2, 3, 7, 13, 83] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp13.down, pp83.down, trivial⟩⟩
private def pp46601 : PLift (Nat.Prime 46601) := ⟨certify 46601 3 [2, 2, 2, 5, 5, 233] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp5.down, pp233.down, trivial⟩⟩
private def pp46649 : PLift (Nat.Prime 46649) := ⟨certify 46649 15 [2, 2, 2, 7, 7, 7, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp7.down, pp7.down, pp7.down, pp17.down, trivial⟩⟩
private def pp12119 : PLift (Nat.Prime 12119) := ⟨certify 12119 7 [2, 73, 83] (by decide +kernel)
  ⟨pp2.down, pp73.down, pp83.down, trivial⟩⟩
private def pp24239 : PLift (Nat.Prime 24239) := ⟨certify 24239 13 [2, 12119] (by decide +kernel)
  ⟨pp2.down, pp12119.down, trivial⟩⟩
private def pp48479 : PLift (Nat.Prime 48479) := ⟨certify 48479 7 [2, 24239] (by decide +kernel)
  ⟨pp2.down, pp24239.down, trivial⟩⟩
private def pp48823 : PLift (Nat.Prime 48823) := ⟨certify 48823 5 [2, 3, 79, 103] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp79.down, pp103.down, trivial⟩⟩
private def pp48907 : PLift (Nat.Prime 48907) := ⟨certify 48907 2 [2, 3, 3, 11, 13, 19] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp11.down, pp13.down, pp19.down, trivial⟩⟩
private def pp55849 : PLift (Nat.Prime 55849) := ⟨certify 55849 14 [2, 2, 2, 3, 13, 179] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp13.down, pp179.down, trivial⟩⟩
private def pp55897 : PLift (Nat.Prime 55897) := ⟨certify 55897 5 [2, 2, 2, 3, 17, 137] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp17.down, pp137.down, trivial⟩⟩
private def pp59221 : PLift (Nat.Prime 59221) := ⟨certify 59221 2 [2, 2, 3, 3, 5, 7, 47] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp47.down, trivial⟩⟩
private def pp59467 : PLift (Nat.Prime 59467) := ⟨certify 59467 2 [2, 3, 11, 17, 53] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp11.down, pp17.down, pp53.down, trivial⟩⟩
private def pp59581 : PLift (Nat.Prime 59581) := ⟨certify 59581 6 [2, 2, 3, 3, 5, 331] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp331.down, trivial⟩⟩
private def pp61681 : PLift (Nat.Prime 61681) := ⟨certify 61681 29 [2, 2, 2, 2, 3, 5, 257] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp257.down, trivial⟩⟩
private def pp62081 : PLift (Nat.Prime 62081) := ⟨certify 62081 6 [2, 2, 2, 2, 2, 2, 2, 5, 97] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp97.down, trivial⟩⟩
private def pp63601 : PLift (Nat.Prime 63601) := ⟨certify 63601 7 [2, 2, 2, 2, 3, 5, 5, 53] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp53.down, trivial⟩⟩
private def pp64171 : PLift (Nat.Prime 64171) := ⟨certify 64171 7 [2, 3, 3, 5, 23, 31] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp23.down, pp31.down, trivial⟩⟩
private def pp389 : PLift (Nat.Prime 389) := ⟨certify 389 2 [2, 2, 97] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp97.down, trivial⟩⟩
private def pp65353 : PLift (Nat.Prime 65353) := ⟨certify 65353 5 [2, 2, 2, 3, 7, 389] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, pp389.down, trivial⟩⟩
private def pp65537 : PLift (Nat.Prime 65537) := ⟨certify 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, trivial⟩⟩
private def pp65551 : PLift (Nat.Prime 65551) := ⟨certify 65551 6 [2, 3, 5, 5, 19, 23] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp19.down, pp23.down, trivial⟩⟩
private def pp66739 : PLift (Nat.Prime 66739) := ⟨certify 66739 2 [2, 3, 7, 7, 227] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp7.down, pp227.down, trivial⟩⟩
private def pp68743 : PLift (Nat.Prime 68743) := ⟨certify 68743 3 [2, 3, 3, 3, 19, 67] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp19.down, pp67.down, trivial⟩⟩
private def pp70841 : PLift (Nat.Prime 70841) := ⟨certify 70841 3 [2, 2, 2, 5, 7, 11, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp7.down, pp11.down, pp23.down, trivial⟩⟩
private def pp71821 : PLift (Nat.Prime 71821) := ⟨certify 71821 2 [2, 2, 3, 3, 3, 5, 7, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp7.down, pp19.down, trivial⟩⟩
private def pp75571 : PLift (Nat.Prime 75571) := ⟨certify 75571 2 [2, 3, 5, 11, 229] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp11.down, pp229.down, trivial⟩⟩
private def pp76651 : PLift (Nat.Prime 76651) := ⟨certify 76651 3 [2, 3, 5, 5, 7, 73] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp7.down, pp73.down, trivial⟩⟩
private def pp76913 : PLift (Nat.Prime 76913) := ⟨certify 76913 3 [2, 2, 2, 2, 11, 19, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp11.down, pp19.down, pp23.down, trivial⟩⟩
private def pp443 : PLift (Nat.Prime 443) := ⟨certify 443 2 [2, 13, 17] (by decide +kernel)
  ⟨pp2.down, pp13.down, pp17.down, trivial⟩⟩
private def pp77969 : PLift (Nat.Prime 77969) := ⟨certify 77969 3 [2, 2, 2, 2, 11, 443] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp11.down, pp443.down, trivial⟩⟩
private def pp80473 : PLift (Nat.Prime 80473) := ⟨certify 80473 5 [2, 2, 2, 3, 7, 479] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, pp479.down, trivial⟩⟩
private def pp4519 : PLift (Nat.Prime 4519) := ⟨certify 4519 3 [2, 3, 3, 251] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp251.down, trivial⟩⟩
private def pp81343 : PLift (Nat.Prime 81343) := ⟨certify 81343 6 [2, 3, 3, 4519] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp4519.down, trivial⟩⟩
private def pp83233 : PLift (Nat.Prime 83233) := ⟨certify 83233 7 [2, 2, 2, 2, 2, 3, 3, 17, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp17.down, pp17.down, trivial⟩⟩
private def pp83641 : PLift (Nat.Prime 83641) := ⟨certify 83641 7 [2, 2, 2, 3, 5, 17, 41] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp17.down, pp41.down, trivial⟩⟩
private def pp10631 : PLift (Nat.Prime 10631) := ⟨certify 10631 11 [2, 5, 1063] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp1063.down, trivial⟩⟩
private def pp85049 : PLift (Nat.Prime 85049) := ⟨certify 85049 3 [2, 2, 2, 10631] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp10631.down, trivial⟩⟩
private def pp86353 : PLift (Nat.Prime 86353) := ⟨certify 86353 10 [2, 2, 2, 2, 3, 7, 257] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, pp257.down, trivial⟩⟩
private def pp86461 : PLift (Nat.Prime 86461) := ⟨certify 86461 2 [2, 2, 3, 5, 11, 131] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp11.down, pp131.down, trivial⟩⟩
private def pp88741 : PLift (Nat.Prime 88741) := ⟨certify 88741 2 [2, 2, 3, 3, 5, 17, 29] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp17.down, pp29.down, trivial⟩⟩
private def pp92251 : PLift (Nat.Prime 92251) := ⟨certify 92251 2 [2, 3, 3, 5, 5, 5, 41] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp5.down, pp5.down, pp41.down, trivial⟩⟩
private def pp92723 : PLift (Nat.Prime 92723) := ⟨certify 92723 2 [2, 7, 37, 179] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp37.down, pp179.down, trivial⟩⟩
private def pp23563 : PLift (Nat.Prime 23563) := ⟨certify 23563 2 [2, 3, 3, 7, 11, 17] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp11.down, pp17.down, trivial⟩⟩
private def pp94253 : PLift (Nat.Prime 94253) := ⟨certify 94253 2 [2, 2, 23563] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp23563.down, trivial⟩⟩
private def pp100801 : PLift (Nat.Prime 100801) := ⟨certify 100801 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp5.down, pp7.down, trivial⟩⟩
private def pp111641 : PLift (Nat.Prime 111641) := ⟨certify 111641 3 [2, 2, 2, 5, 2791] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp2791.down, trivial⟩⟩
private def pp111949 : PLift (Nat.Prime 111949) := ⟨certify 111949 2 [2, 2, 3, 19, 491] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp19.down, pp491.down, trivial⟩⟩
private def pp112997 : PLift (Nat.Prime 112997) := ⟨certify 112997 2 [2, 2, 13, 41, 53] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp13.down, pp41.down, pp53.down, trivial⟩⟩
private def pp113233 : PLift (Nat.Prime 113233) := ⟨certify 113233 5 [2, 2, 2, 2, 3, 7, 337] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, pp337.down, trivial⟩⟩
private def pp117307 : PLift (Nat.Prime 117307) := ⟨certify 117307 5 [2, 3, 3, 7, 7, 7, 19] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp7.down, pp7.down, pp19.down, trivial⟩⟩
private def pp2411 : PLift (Nat.Prime 2411) := ⟨certify 2411 6 [2, 5, 241] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp241.down, trivial⟩⟩
private def pp120551 : PLift (Nat.Prime 120551) := ⟨certify 120551 7 [2, 5, 5, 2411] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp2411.down, trivial⟩⟩
private def pp121369 : PLift (Nat.Prime 121369) := ⟨certify 121369 7 [2, 2, 2, 3, 13, 389] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp13.down, pp389.down, trivial⟩⟩
private def pp121789 : PLift (Nat.Prime 121789) := ⟨certify 121789 6 [2, 2, 3, 3, 17, 199] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp17.down, pp199.down, trivial⟩⟩
private def pp122921 : PLift (Nat.Prime 122921) := ⟨certify 122921 3 [2, 2, 2, 5, 7, 439] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp7.down, pp439.down, trivial⟩⟩
private def pp123757 : PLift (Nat.Prime 123757) := ⟨certify 123757 2 [2, 2, 3, 10313] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp10313.down, trivial⟩⟩
private def pp125539 : PLift (Nat.Prime 125539) := ⟨certify 125539 3 [2, 3, 7, 7, 7, 61] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp7.down, pp7.down, pp61.down, trivial⟩⟩
private def pp128341 : PLift (Nat.Prime 128341) := ⟨certify 128341 2 [2, 2, 3, 3, 5, 23, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp23.down, pp31.down, trivial⟩⟩
private def pp131071 : PLift (Nat.Prime 131071) := ⟨certify 131071 3 [2, 3, 5, 17, 257] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp17.down, pp257.down, trivial⟩⟩
private def pp135721 : PLift (Nat.Prime 135721) := ⟨certify 135721 7 [2, 2, 2, 3, 3, 5, 13, 29] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp13.down, pp29.down, trivial⟩⟩
private def pp139921 : PLift (Nat.Prime 139921) := ⟨certify 139921 7 [2, 2, 2, 2, 3, 5, 11, 53] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp11.down, pp53.down, trivial⟩⟩
private def pp143263 : PLift (Nat.Prime 143263) := ⟨certify 143263 29 [2, 3, 3, 3, 7, 379] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp7.down, pp379.down, trivial⟩⟩
private def pp145861 : PLift (Nat.Prime 145861) := ⟨certify 145861 2 [2, 2, 3, 5, 11, 13, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp11.down, pp13.down, pp17.down, trivial⟩⟩
private def pp151201 : PLift (Nat.Prime 151201) := ⟨certify 151201 17 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp5.down, pp7.down, trivial⟩⟩
private def pp599 : PLift (Nat.Prime 599) := ⟨certify 599 7 [2, 13, 23] (by decide +kernel)
  ⟨pp2.down, pp13.down, pp23.down, trivial⟩⟩
private def pp154543 : PLift (Nat.Prime 154543) := ⟨certify 154543 3 [2, 3, 43, 599] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp43.down, pp599.down, trivial⟩⟩
private def pp155269 : PLift (Nat.Prime 155269) := ⟨certify 155269 6 [2, 2, 3, 3, 19, 227] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp19.down, pp227.down, trivial⟩⟩
private def pp158341 : PLift (Nat.Prime 158341) := ⟨certify 158341 2 [2, 2, 3, 5, 7, 13, 29] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp13.down, pp29.down, trivial⟩⟩
private def pp159871 : PLift (Nat.Prime 159871) := ⟨certify 159871 6 [2, 3, 5, 73, 73] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp73.down, pp73.down, trivial⟩⟩
private def pp160967 : PLift (Nat.Prime 160967) := ⟨certify 160967 5 [2, 13, 41, 151] (by decide +kernel)
  ⟨pp2.down, pp13.down, pp41.down, pp151.down, trivial⟩⟩
private def pp2699 : PLift (Nat.Prime 2699) := ⟨certify 2699 2 [2, 19, 71] (by decide +kernel)
  ⟨pp2.down, pp19.down, pp71.down, trivial⟩⟩
private def pp5399 : PLift (Nat.Prime 5399) := ⟨certify 5399 7 [2, 2699] (by decide +kernel)
  ⟨pp2.down, pp2699.down, trivial⟩⟩
private def pp161971 : PLift (Nat.Prime 161971) := ⟨certify 161971 10 [2, 3, 5, 5399] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5399.down, trivial⟩⟩
private def pp162709 : PLift (Nat.Prime 162709) := ⟨certify 162709 2 [2, 2, 3, 7, 13, 149] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp13.down, pp149.down, trivial⟩⟩
private def pp10597 : PLift (Nat.Prime 10597) := ⟨certify 10597 5 [2, 2, 3, 883] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp883.down, trivial⟩⟩
private def pp169553 : PLift (Nat.Prime 169553) := ⟨certify 169553 3 [2, 2, 2, 2, 10597] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp10597.down, trivial⟩⟩
private def pp174763 : PLift (Nat.Prime 174763) := ⟨certify 174763 17 [2, 3, 3, 7, 19, 73] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp19.down, pp73.down, trivial⟩⟩
private def pp178481 : PLift (Nat.Prime 178481) := ⟨certify 178481 3 [2, 2, 2, 2, 5, 23, 97] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp23.down, pp97.down, trivial⟩⟩
private def pp184417 : PLift (Nat.Prime 184417) := ⟨certify 184417 10 [2, 2, 2, 2, 2, 3, 17, 113] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp17.down, pp113.down, trivial⟩⟩
private def pp189901 : PLift (Nat.Prime 189901) := ⟨certify 189901 2 [2, 2, 3, 3, 5, 5, 211] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp5.down, pp211.down, trivial⟩⟩
private def pp383 : PLift (Nat.Prime 383) := ⟨certify 383 5 [2, 191] (by decide +kernel)
  ⟨pp2.down, pp191.down, trivial⟩⟩
private def pp23747 : PLift (Nat.Prime 23747) := ⟨certify 23747 2 [2, 31, 383] (by decide +kernel)
  ⟨pp2.down, pp31.down, pp383.down, trivial⟩⟩
private def pp189977 : PLift (Nat.Prime 189977) := ⟨certify 189977 3 [2, 2, 2, 23747] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp23747.down, trivial⟩⟩
private def pp199081 : PLift (Nat.Prime 199081) := ⟨certify 199081 17 [2, 2, 2, 3, 3, 5, 7, 79] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp79.down, trivial⟩⟩
private def pp201961 : PLift (Nat.Prime 201961) := ⟨certify 201961 13 [2, 2, 2, 3, 3, 3, 5, 11, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp11.down, pp17.down, trivial⟩⟩
private def pp1559 : PLift (Nat.Prime 1559) := ⟨certify 1559 19 [2, 19, 41] (by decide +kernel)
  ⟨pp2.down, pp19.down, pp41.down, trivial⟩⟩
private def pp215143 : PLift (Nat.Prime 215143) := ⟨certify 215143 5 [2, 3, 23, 1559] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp23.down, pp1559.down, trivial⟩⟩
private def pp218461 : PLift (Nat.Prime 218461) := ⟨certify 218461 6 [2, 2, 3, 5, 11, 331] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp11.down, pp331.down, trivial⟩⟩
private def pp463 : PLift (Nat.Prime 463) := ⟨certify 463 3 [2, 3, 7, 11] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp11.down, trivial⟩⟩
private def pp226871 : PLift (Nat.Prime 226871) := ⟨certify 226871 13 [2, 5, 7, 7, 463] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp7.down, pp463.down, trivial⟩⟩
private def pp29009 : PLift (Nat.Prime 29009) := ⟨certify 29009 3 [2, 2, 2, 2, 7, 7, 37] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp7.down, pp7.down, pp37.down, trivial⟩⟩
private def pp232073 : PLift (Nat.Prime 232073) := ⟨certify 232073 3 [2, 2, 2, 29009] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp29009.down, trivial⟩⟩
private def pp235003 : PLift (Nat.Prime 235003) := ⟨certify 235003 2 [2, 3, 53, 739] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp53.down, pp739.down, trivial⟩⟩
private def pp260191 : PLift (Nat.Prime 260191) := ⟨certify 260191 6 [2, 3, 3, 5, 7, 7, 59] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp7.down, pp59.down, trivial⟩⟩
private def pp262321 : PLift (Nat.Prime 262321) := ⟨certify 262321 13 [2, 2, 2, 2, 3, 5, 1093] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp1093.down, trivial⟩⟩
private def pp262657 : PLift (Nat.Prime 262657) := ⟨certify 262657 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp19.down, trivial⟩⟩
private def pp7057 : PLift (Nat.Prime 7057) := ⟨certify 7057 5 [2, 2, 2, 2, 3, 3, 7, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp7.down, pp7.down, trivial⟩⟩
private def pp282281 : PLift (Nat.Prime 282281) := ⟨certify 282281 3 [2, 2, 2, 5, 7057] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp7057.down, trivial⟩⟩
private def pp292561 : PLift (Nat.Prime 292561) := ⟨certify 292561 7 [2, 2, 2, 2, 3, 5, 23, 53] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp23.down, pp53.down, trivial⟩⟩
private def pp14633 : PLift (Nat.Prime 14633) := ⟨certify 14633 3 [2, 2, 2, 31, 59] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp31.down, pp59.down, trivial⟩⟩
private def pp292661 : PLift (Nat.Prime 292661) := ⟨certify 292661 2 [2, 2, 5, 14633] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp14633.down, trivial⟩⟩
private def pp13339 : PLift (Nat.Prime 13339) := ⟨certify 13339 2 [2, 3, 3, 3, 13, 19] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp13.down, pp19.down, trivial⟩⟩
private def pp293459 : PLift (Nat.Prime 293459) := ⟨certify 293459 2 [2, 11, 13339] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp13339.down, trivial⟩⟩
private def pp319411 : PLift (Nat.Prime 319411) := ⟨certify 319411 2 [2, 3, 3, 3, 5, 7, 13, 13] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp7.down, pp13.down, pp13.down, trivial⟩⟩
private def pp1069 : PLift (Nat.Prime 1069) := ⟨certify 1069 6 [2, 2, 3, 89] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp89.down, trivial⟩⟩
private def pp352771 : PLift (Nat.Prime 352771) := ⟨certify 352771 3 [2, 3, 5, 11, 1069] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp11.down, pp1069.down, trivial⟩⟩
private def pp353641 : PLift (Nat.Prime 353641) := ⟨certify 353641 11 [2, 2, 2, 3, 5, 7, 421] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp421.down, trivial⟩⟩
private def pp363889 : PLift (Nat.Prime 363889) := ⟨certify 363889 13 [2, 2, 2, 2, 3, 3, 7, 19, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp7.down, pp19.down, pp19.down, trivial⟩⟩
private def pp368089 : PLift (Nat.Prime 368089) := ⟨certify 368089 11 [2, 2, 2, 3, 7, 7, 313] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, pp7.down, pp313.down, trivial⟩⟩
private def pp368551 : PLift (Nat.Prime 368551) := ⟨certify 368551 7 [2, 3, 3, 3, 3, 5, 5, 7, 13] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, pp5.down, pp7.down, pp13.down, trivial⟩⟩
private def pp377011 : PLift (Nat.Prime 377011) := ⟨certify 377011 3 [2, 3, 3, 5, 59, 71] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp59.down, pp71.down, trivial⟩⟩
private def pp390001 : PLift (Nat.Prime 390001) := ⟨certify 390001 7 [2, 2, 2, 2, 3, 5, 5, 5, 5, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp5.down, pp5.down, pp13.down, trivial⟩⟩
private def pp3911 : PLift (Nat.Prime 3911) := ⟨certify 3911 13 [2, 5, 17, 23] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp17.down, pp23.down, trivial⟩⟩
private def pp7823 : PLift (Nat.Prime 7823) := ⟨certify 7823 5 [2, 3911] (by decide +kernel)
  ⟨pp2.down, pp3911.down, trivial⟩⟩
private def pp391151 : PLift (Nat.Prime 391151) := ⟨certify 391151 13 [2, 5, 5, 7823] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp7823.down, trivial⟩⟩
private def pp398581 : PLift (Nat.Prime 398581) := ⟨certify 398581 2 [2, 2, 3, 5, 7, 13, 73] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp13.down, pp73.down, trivial⟩⟩
private def pp401201 : PLift (Nat.Prime 401201) := ⟨certify 401201 6 [2, 2, 2, 2, 5, 5, 17, 59] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp5.down, pp17.down, pp59.down, trivial⟩⟩
private def pp3733 : PLift (Nat.Prime 3733) := ⟨certify 3733 2 [2, 2, 3, 311] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp311.down, trivial⟩⟩
private def pp470359 : PLift (Nat.Prime 470359) := ⟨certify 470359 12 [2, 3, 3, 7, 3733] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp3733.down, trivial⟩⟩
private def pp492103 : PLift (Nat.Prime 492103) := ⟨certify 492103 23 [2, 3, 3, 3, 13, 701] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp13.down, pp701.down, trivial⟩⟩
private def pp509653 : PLift (Nat.Prime 509653) := ⟨certify 509653 6 [2, 2, 3, 3, 3, 3, 11, 11, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp11.down, pp11.down, pp13.down, trivial⟩⟩
private def pp519499 : PLift (Nat.Prime 519499) := ⟨certify 519499 2 [2, 3, 3, 7, 7, 19, 31] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp7.down, pp19.down, pp31.down, trivial⟩⟩
private def pp522061 : PLift (Nat.Prime 522061) := ⟨certify 522061 6 [2, 2, 3, 5, 7, 11, 113] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp11.down, pp113.down, trivial⟩⟩
private def pp524287 : PLift (Nat.Prime 524287) := ⟨certify 524287 3 [2, 3, 3, 3, 7, 19, 73] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp7.down, pp19.down, pp73.down, trivial⟩⟩
private def pp530713 : PLift (Nat.Prime 530713) := ⟨certify 530713 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp3.down, pp3.down, pp7.down, pp13.down, trivial⟩⟩
private def pp536513 : PLift (Nat.Prime 536513) := ⟨certify 536513 5 [2, 2, 2, 2, 2, 2, 83, 101] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp83.down, pp101.down, trivial⟩⟩
private def pp2689 : PLift (Nat.Prime 2689) := ⟨certify 2689 19 [2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, trivial⟩⟩
private def pp548557 : PLift (Nat.Prime 548557) := ⟨certify 548557 5 [2, 2, 3, 17, 2689] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp17.down, pp2689.down, trivial⟩⟩
private def pp552301 : PLift (Nat.Prime 552301) := ⟨certify 552301 6 [2, 2, 3, 5, 5, 7, 263] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp7.down, pp263.down, trivial⟩⟩
private def pp552793 : PLift (Nat.Prime 552793) := ⟨certify 552793 5 [2, 2, 2, 3, 31, 743] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp31.down, pp743.down, trivial⟩⟩
private def pp19213 : PLift (Nat.Prime 19213) := ⟨certify 19213 5 [2, 2, 3, 1601] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp1601.down, trivial⟩⟩
private def pp576391 : PLift (Nat.Prime 576391) := ⟨certify 576391 6 [2, 3, 5, 19213] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp19213.down, trivial⟩⟩
private def pp577531 : PLift (Nat.Prime 577531) := ⟨certify 577531 11 [2, 3, 3, 3, 3, 5, 23, 31] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, pp23.down, pp31.down, trivial⟩⟩
private def pp579281 : PLift (Nat.Prime 579281) := ⟨certify 579281 11 [2, 2, 2, 2, 5, 13, 557] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp13.down, pp557.down, trivial⟩⟩
private def pp947 : PLift (Nat.Prime 947) := ⟨certify 947 2 [2, 11, 43] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp43.down, trivial⟩⟩
private def pp41669 : PLift (Nat.Prime 41669) := ⟨certify 41669 2 [2, 2, 11, 947] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp11.down, pp947.down, trivial⟩⟩
private def pp583367 : PLift (Nat.Prime 583367) := ⟨certify 583367 5 [2, 7, 41669] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp41669.down, trivial⟩⟩
private def pp293 : PLift (Nat.Prime 293) := ⟨certify 293 2 [2, 2, 73] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp73.down, trivial⟩⟩
private def pp599479 : PLift (Nat.Prime 599479) := ⟨certify 599479 6 [2, 3, 11, 31, 293] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp11.down, pp31.down, pp293.down, trivial⟩⟩
private def pp1493 : PLift (Nat.Prime 1493) := ⟨certify 1493 2 [2, 2, 373] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp373.down, trivial⟩⟩
private def pp20903 : PLift (Nat.Prime 20903) := ⟨certify 20903 5 [2, 7, 1493] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp1493.down, trivial⟩⟩
private def pp627091 : PLift (Nat.Prime 627091) := ⟨certify 627091 2 [2, 3, 5, 20903] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp20903.down, trivial⟩⟩
private def pp971 : PLift (Nat.Prime 971) := ⟨certify 971 6 [2, 5, 97] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp97.down, trivial⟩⟩
private def pp648629 : PLift (Nat.Prime 648629) := ⟨certify 648629 2 [2, 2, 167, 971] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp167.down, pp971.down, trivial⟩⟩
private def pp649657 : PLift (Nat.Prime 649657) := ⟨certify 649657 5 [2, 2, 2, 3, 3, 7, 1289] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp7.down, pp1289.down, trivial⟩⟩
private def pp684757 : PLift (Nat.Prime 684757) := ⟨certify 684757 5 [2, 2, 3, 3, 23, 827] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp23.down, pp827.down, trivial⟩⟩
private def pp653 : PLift (Nat.Prime 653) := ⟨certify 653 2 [2, 2, 163] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp163.down, trivial⟩⟩
private def pp1307 : PLift (Nat.Prime 1307) := ⟨certify 1307 2 [2, 653] (by decide +kernel)
  ⟨pp2.down, pp653.down, trivial⟩⟩
private def pp684869 : PLift (Nat.Prime 684869) := ⟨certify 684869 3 [2, 2, 131, 1307] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp131.down, pp1307.down, trivial⟩⟩
private def pp697381 : PLift (Nat.Prime 697381) := ⟨certify 697381 6 [2, 2, 3, 5, 59, 197] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp59.down, pp197.down, trivial⟩⟩
private def pp732541 : PLift (Nat.Prime 732541) := ⟨certify 732541 10 [2, 2, 3, 5, 29, 421] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp29.down, pp421.down, trivial⟩⟩
private def pp797161 : PLift (Nat.Prime 797161) := ⟨certify 797161 17 [2, 2, 2, 3, 5, 7, 13, 73] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp13.down, pp73.down, trivial⟩⟩
private def pp830833 : PLift (Nat.Prime 830833) := ⟨certify 830833 15 [2, 2, 2, 2, 3, 19, 911] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp19.down, pp911.down, trivial⟩⟩
private def pp861001 : PLift (Nat.Prime 861001) := ⟨certify 861001 13 [2, 2, 2, 3, 5, 5, 5, 7, 41] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp5.down, pp7.down, pp41.down, trivial⟩⟩
private def pp863693 : PLift (Nat.Prime 863693) := ⟨certify 863693 2 [2, 2, 263, 821] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp263.down, pp821.down, trivial⟩⟩
private def pp797 : PLift (Nat.Prime 797) := ⟨certify 797 2 [2, 2, 199] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp199.down, trivial⟩⟩
private def pp889453 : PLift (Nat.Prime 889453) := ⟨certify 889453 2 [2, 2, 3, 3, 31, 797] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp31.down, pp797.down, trivial⟩⟩
private def pp21391 : PLift (Nat.Prime 21391) := ⟨certify 21391 6 [2, 3, 5, 23, 31] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp23.down, pp31.down, trivial⟩⟩
private def pp898423 : PLift (Nat.Prime 898423) := ⟨certify 898423 3 [2, 3, 7, 21391] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp21391.down, trivial⟩⟩
private def pp922561 : PLift (Nat.Prime 922561) := ⟨certify 922561 7 [2, 2, 2, 2, 2, 2, 3, 5, 31, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp31.down, pp31.down, trivial⟩⟩
private def pp51481 : PLift (Nat.Prime 51481) := ⟨certify 51481 17 [2, 2, 2, 3, 3, 5, 11, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp11.down, pp13.down, trivial⟩⟩
private def pp926659 : PLift (Nat.Prime 926659) := ⟨certify 926659 2 [2, 3, 3, 51481] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp51481.down, trivial⟩⟩
private def pp973001 : PLift (Nat.Prime 973001) := ⟨certify 973001 3 [2, 2, 2, 5, 5, 5, 7, 139] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp5.down, pp5.down, pp7.down, pp139.down, trivial⟩⟩
private def pp990151 : PLift (Nat.Prime 990151) := ⟨certify 990151 12 [2, 3, 5, 5, 7, 23, 41] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp7.down, pp23.down, pp41.down, trivial⟩⟩
private def pp1009153 : PLift (Nat.Prime 1009153) := ⟨certify 1009153 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 73] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp73.down, trivial⟩⟩
private def pp1071817 : PLift (Nat.Prime 1071817) := ⟨certify 1071817 5 [2, 2, 2, 3, 17, 37, 71] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp17.down, pp37.down, pp71.down, trivial⟩⟩
private def pp587 : PLift (Nat.Prime 587) := ⟨certify 587 2 [2, 293] (by decide +kernel)
  ⟨pp2.down, pp293.down, trivial⟩⟩
private def pp1095343 : PLift (Nat.Prime 1095343) := ⟨certify 1095343 3 [2, 3, 311, 587] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp311.down, pp587.down, trivial⟩⟩
private def pp1097113 : PLift (Nat.Prime 1097113) := ⟨certify 1097113 5 [2, 2, 2, 3, 17, 2689] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp17.down, pp2689.down, trivial⟩⟩
private def pp1141081 : PLift (Nat.Prime 1141081) := ⟨certify 1141081 11 [2, 2, 2, 3, 5, 37, 257] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp37.down, pp257.down, trivial⟩⟩
private def pp1155061 : PLift (Nat.Prime 1155061) := ⟨certify 1155061 2 [2, 2, 3, 3, 3, 3, 5, 23, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, pp23.down, pp31.down, trivial⟩⟩
private def pp5737 : PLift (Nat.Prime 5737) := ⟨certify 5737 5 [2, 2, 2, 3, 239] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp239.down, trivial⟩⟩
private def pp1170349 : PLift (Nat.Prime 1170349) := ⟨certify 1170349 6 [2, 2, 3, 17, 5737] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp17.down, pp5737.down, trivial⟩⟩
private def pp1193557 : PLift (Nat.Prime 1193557) := ⟨certify 1193557 6 [2, 2, 3, 7, 13, 1093] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp13.down, pp1093.down, trivial⟩⟩
private def pp10639 : PLift (Nat.Prime 10639) := ⟨certify 10639 6 [2, 3, 3, 3, 197] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp197.down, trivial⟩⟩
private def pp1212847 : PLift (Nat.Prime 1212847) := ⟨certify 1212847 5 [2, 3, 19, 10639] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp19.down, pp10639.down, trivial⟩⟩
private def pp1049 : PLift (Nat.Prime 1049) := ⟨certify 1049 3 [2, 2, 2, 131] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp131.down, trivial⟩⟩
private def pp2099 : PLift (Nat.Prime 2099) := ⟨certify 2099 2 [2, 1049] (by decide +kernel)
  ⟨pp2.down, pp1049.down, trivial⟩⟩
private def pp1238411 : PLift (Nat.Prime 1238411) := ⟨certify 1238411 6 [2, 5, 59, 2099] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp59.down, pp2099.down, trivial⟩⟩
private def pp1270657 : PLift (Nat.Prime 1270657) := ⟨certify 1270657 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 1103] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp1103.down, trivial⟩⟩
private def pp1307261 : PLift (Nat.Prime 1307261) := ⟨certify 1307261 2 [2, 2, 5, 163, 401] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp163.down, pp401.down, trivial⟩⟩
private def pp1395943 : PLift (Nat.Prime 1395943) := ⟨certify 1395943 3 [2, 3, 197, 1181] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp197.down, pp1181.down, trivial⟩⟩
private def pp1609669 : PLift (Nat.Prime 1609669) := ⟨certify 1609669 6 [2, 2, 3, 3, 61, 733] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp61.down, pp733.down, trivial⟩⟩
private def pp1623931 : PLift (Nat.Prime 1623931) := ⟨certify 1623931 17 [2, 3, 5, 7, 11, 19, 37] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp7.down, pp11.down, pp19.down, pp37.down, trivial⟩⟩
private def pp4649 : PLift (Nat.Prime 4649) := ⟨certify 4649 3 [2, 2, 2, 7, 83] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp7.down, pp83.down, trivial⟩⟩
private def pp1645747 : PLift (Nat.Prime 1645747) := ⟨certify 1645747 2 [2, 3, 59, 4649] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp59.down, pp4649.down, trivial⟩⟩
private def pp1674289 : PLift (Nat.Prime 1674289) := ⟨certify 1674289 26 [2, 2, 2, 2, 3, 3, 7, 11, 151] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp7.down, pp11.down, pp151.down, trivial⟩⟩
private def pp1772893 : PLift (Nat.Prime 1772893) := ⟨certify 1772893 17 [2, 2, 3, 3, 11, 11, 11, 37] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp11.down, pp11.down, pp11.down, pp37.down, trivial⟩⟩
private def pp1793161 : PLift (Nat.Prime 1793161) := ⟨certify 1793161 14 [2, 2, 2, 3, 3, 5, 17, 293] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp17.down, pp293.down, trivial⟩⟩
private def pp69371 : PLift (Nat.Prime 69371) := ⟨certify 69371 2 [2, 5, 7, 991] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp991.down, trivial⟩⟩
private def pp1803647 : PLift (Nat.Prime 1803647) := ⟨certify 1803647 5 [2, 13, 69371] (by decide +kernel)
  ⟨pp2.down, pp13.down, pp69371.down, trivial⟩⟩
private def pp1806113 : PLift (Nat.Prime 1806113) := ⟨certify 1806113 3 [2, 2, 2, 2, 2, 7, 11, 733] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp7.down, pp11.down, pp733.down, trivial⟩⟩
private def pp1824841 : PLift (Nat.Prime 1824841) := ⟨certify 1824841 13 [2, 2, 2, 3, 3, 5, 37, 137] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp37.down, pp137.down, trivial⟩⟩
private def pp2713 : PLift (Nat.Prime 2713) := ⟨certify 2713 5 [2, 2, 2, 3, 113] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp113.down, trivial⟩⟩
private def pp2099863 : PLift (Nat.Prime 2099863) := ⟨certify 2099863 3 [2, 3, 3, 43, 2713] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp43.down, pp2713.down, trivial⟩⟩
private def pp6551 : PLift (Nat.Prime 6551) := ⟨certify 6551 17 [2, 5, 5, 131] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp131.down, trivial⟩⟩
private def pp170327 : PLift (Nat.Prime 170327) := ⟨certify 170327 5 [2, 13, 6551] (by decide +kernel)
  ⟨pp2.down, pp13.down, pp6551.down, trivial⟩⟩
private def pp2384579 : PLift (Nat.Prime 2384579) := ⟨certify 2384579 2 [2, 7, 170327] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp170327.down, trivial⟩⟩
private def pp2460181 : PLift (Nat.Prime 2460181) := ⟨certify 2460181 2 [2, 2, 3, 5, 131, 313] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp131.down, pp313.down, trivial⟩⟩
private def pp2601481 : PLift (Nat.Prime 2601481) := ⟨certify 2601481 17 [2, 2, 2, 3, 5, 7, 19, 163] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp19.down, pp163.down, trivial⟩⟩
private def pp2695351 : PLift (Nat.Prime 2695351) := ⟨certify 2695351 3 [2, 3, 5, 5, 7, 17, 151] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp7.down, pp17.down, pp151.down, trivial⟩⟩
private def pp2796203 : PLift (Nat.Prime 2796203) := ⟨certify 2796203 5 [2, 23, 89, 683] (by decide +kernel)
  ⟨pp2.down, pp23.down, pp89.down, pp683.down, trivial⟩⟩
private def pp2961121 : PLift (Nat.Prime 2961121) := ⟨certify 2961121 13 [2, 2, 2, 2, 2, 3, 5, 31, 199] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp31.down, pp199.down, trivial⟩⟩
private def pp2179 : PLift (Nat.Prime 2179) := ⟨certify 2179 7 [2, 3, 3, 11, 11] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp11.down, pp11.down, trivial⟩⟩
private def pp3033169 : PLift (Nat.Prime 3033169) := ⟨certify 3033169 7 [2, 2, 2, 2, 3, 29, 2179] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp29.down, pp2179.down, trivial⟩⟩
private def pp3247921 : PLift (Nat.Prime 3247921) := ⟨certify 3247921 7 [2, 2, 2, 2, 3, 3, 5, 13, 347] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp13.down, pp347.down, trivial⟩⟩
private def pp3256411 : PLift (Nat.Prime 3256411) := ⟨certify 3256411 11 [2, 3, 5, 19, 29, 197] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp19.down, pp29.down, pp197.down, trivial⟩⟩
private def pp3348577 : PLift (Nat.Prime 3348577) := ⟨certify 3348577 13 [2, 2, 2, 2, 2, 3, 3, 7, 11, 151] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp7.down, pp11.down, pp151.down, trivial⟩⟩
private def pp56821 : PLift (Nat.Prime 56821) := ⟨certify 56821 6 [2, 2, 3, 5, 947] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp947.down, trivial⟩⟩
private def pp3409261 : PLift (Nat.Prime 3409261) := ⟨certify 3409261 6 [2, 2, 3, 5, 56821] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp56821.down, trivial⟩⟩
private def pp3500201 : PLift (Nat.Prime 3500201) := ⟨certify 3500201 3 [2, 2, 2, 5, 5, 11, 37, 43] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp5.down, pp5.down, pp11.down, pp37.down, pp43.down, trivial⟩⟩
private def pp3729181 : PLift (Nat.Prime 3729181) := ⟨certify 3729181 6 [2, 2, 3, 5, 7, 13, 683] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp13.down, pp683.down, trivial⟩⟩
private def pp3798019 : PLift (Nat.Prime 3798019) := ⟨certify 3798019 3 [2, 3, 3, 7, 43, 701] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp43.down, pp701.down, trivial⟩⟩
private def pp4373 : PLift (Nat.Prime 4373) := ⟨certify 4373 2 [2, 2, 1093] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp1093.down, trivial⟩⟩
private def pp8747 : PLift (Nat.Prime 8747) := ⟨certify 8747 2 [2, 4373] (by decide +kernel)
  ⟨pp2.down, pp4373.down, trivial⟩⟩
private def pp3883669 : PLift (Nat.Prime 3883669) := ⟨certify 3883669 6 [2, 2, 3, 37, 8747] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp37.down, pp8747.down, trivial⟩⟩
private def pp3909799 : PLift (Nat.Prime 3909799) := ⟨certify 3909799 6 [2, 3, 3, 83, 2617] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp83.down, pp2617.down, trivial⟩⟩
private def pp3981071 : PLift (Nat.Prime 3981071) := ⟨certify 3981071 17 [2, 5, 19, 23, 911] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp19.down, pp23.down, pp911.down, trivial⟩⟩
private def pp4447 : PLift (Nat.Prime 4447) := ⟨certify 4447 3 [2, 3, 3, 13, 19] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp13.down, pp19.down, trivial⟩⟩
private def pp4313591 : PLift (Nat.Prime 4313591) := ⟨certify 4313591 17 [2, 5, 97, 4447] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp97.down, pp4447.down, trivial⟩⟩
private def pp4404047 : PLift (Nat.Prime 4404047) := ⟨certify 4404047 5 [2, 31, 251, 283] (by decide +kernel)
  ⟨pp2.down, pp31.down, pp251.down, pp283.down, trivial⟩⟩
private def pp6869 : PLift (Nat.Prime 6869) := ⟨certify 6869 2 [2, 2, 17, 101] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp17.down, pp101.down, trivial⟩⟩
private def pp4822039 : PLift (Nat.Prime 4822039) := ⟨certify 4822039 3 [2, 3, 3, 3, 13, 6869] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp13.down, pp6869.down, trivial⟩⟩
private def pp212677 : PLift (Nat.Prime 212677) := ⟨certify 212677 2 [2, 2, 3, 37, 479] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp37.down, pp479.down, trivial⟩⟩
private def pp5104249 : PLift (Nat.Prime 5104249) := ⟨certify 5104249 7 [2, 2, 2, 3, 212677] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp212677.down, trivial⟩⟩
private def pp5229043 : PLift (Nat.Prime 5229043) := ⟨certify 5229043 26 [2, 3, 7, 13, 61, 157] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp13.down, pp61.down, pp157.down, trivial⟩⟩
private def pp8663 : PLift (Nat.Prime 8663) := ⟨certify 8663 5 [2, 61, 71] (by decide +kernel)
  ⟨pp2.down, pp61.down, pp71.down, trivial⟩⟩
private def pp17327 : PLift (Nat.Prime 17327) := ⟨certify 17327 5 [2, 8663] (by decide +kernel)
  ⟨pp2.down, pp8663.down, trivial⟩⟩
private def pp5336717 : PLift (Nat.Prime 5336717) := ⟨certify 5336717 3 [2, 2, 7, 11, 17327] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp11.down, pp17327.down, trivial⟩⟩
private def pp5390701 : PLift (Nat.Prime 5390701) := ⟨certify 5390701 6 [2, 2, 3, 5, 5, 7, 17, 151] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp7.down, pp17.down, pp151.down, trivial⟩⟩
private def pp5644087 : PLift (Nat.Prime 5644087) := ⟨certify 5644087 3 [2, 3, 7, 61, 2203] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp61.down, pp2203.down, trivial⟩⟩
private def pp117701 : PLift (Nat.Prime 117701) := ⟨certify 117701 2 [2, 2, 5, 5, 11, 107] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp5.down, pp11.down, pp107.down, trivial⟩⟩
private def pp5885051 : PLift (Nat.Prime 5885051) := ⟨certify 5885051 2 [2, 5, 5, 117701] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp117701.down, trivial⟩⟩
private def pp19073 : PLift (Nat.Prime 19073) := ⟨certify 19073 3 [2, 2, 2, 2, 2, 2, 2, 149] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp149.down, trivial⟩⟩
private def pp6294091 : PLift (Nat.Prime 6294091) := ⟨certify 6294091 10 [2, 3, 5, 11, 19073] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp11.down, pp19073.down, trivial⟩⟩
private def pp17911 : PLift (Nat.Prime 17911) := ⟨certify 17911 3 [2, 3, 3, 5, 199] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp199.down, trivial⟩⟩
private def pp6304673 : PLift (Nat.Prime 6304673) := ⟨certify 6304673 3 [2, 2, 2, 2, 2, 11, 17911] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp11.down, pp17911.down, trivial⟩⟩
private def pp6662063 : PLift (Nat.Prime 6662063) := ⟨certify 6662063 5 [2, 11, 17, 47, 379] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp17.down, pp47.down, pp379.down, trivial⟩⟩
private def pp17449 : PLift (Nat.Prime 17449) := ⟨certify 17449 14 [2, 2, 2, 3, 727] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp727.down, trivial⟩⟩
private def pp6700417 : PLift (Nat.Prime 6700417) := ⟨certify 6700417 5 [2, 2, 2, 2, 2, 2, 2, 3, 17449] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp17449.down, trivial⟩⟩
private def pp51151 : PLift (Nat.Prime 51151) := ⟨certify 51151 3 [2, 3, 5, 5, 11, 31] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp11.down, pp31.down, trivial⟩⟩
private def pp1125323 : PLift (Nat.Prime 1125323) := ⟨certify 1125323 2 [2, 11, 51151] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp51151.down, trivial⟩⟩
private def pp6751939 : PLift (Nat.Prime 6751939) := ⟨certify 6751939 2 [2, 3, 1125323] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp1125323.down, trivial⟩⟩
private def pp6922921 : PLift (Nat.Prime 6922921) := ⟨certify 6922921 7 [2, 2, 2, 3, 5, 31, 1861] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp31.down, pp1861.down, trivial⟩⟩
private def pp7415101 : PLift (Nat.Prime 7415101) := ⟨certify 7415101 2 [2, 2, 3, 3, 5, 5, 7, 11, 107] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp5.down, pp7.down, pp11.down, pp107.down, trivial⟩⟩
private def pp953 : PLift (Nat.Prime 953) := ⟨certify 953 3 [2, 2, 2, 7, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp7.down, pp17.down, trivial⟩⟩
private def pp1907 : PLift (Nat.Prime 1907) := ⟨certify 1907 2 [2, 953] (by decide +kernel)
  ⟨pp2.down, pp953.down, trivial⟩⟩
private def pp7792003 : PLift (Nat.Prime 7792003) := ⟨certify 7792003 2 [2, 3, 3, 227, 1907] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp227.down, pp1907.down, trivial⟩⟩
private def pp2897 : PLift (Nat.Prime 2897) := ⟨certify 2897 3 [2, 2, 2, 2, 181] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp181.down, trivial⟩⟩
private def pp7908811 : PLift (Nat.Prime 7908811) := ⟨certify 7908811 2 [2, 3, 5, 7, 13, 2897] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp7.down, pp13.down, pp2897.down, trivial⟩⟩
private def pp8715961 : PLift (Nat.Prime 8715961) := ⟨certify 8715961 17 [2, 2, 2, 3, 3, 5, 11, 31, 71] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp11.down, pp31.down, pp71.down, trivial⟩⟩
private def pp8901019 : PLift (Nat.Prime 8901019) := ⟨certify 8901019 3 [2, 3, 3, 7, 41, 1723] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp41.down, pp1723.down, trivial⟩⟩
private def pp9170881 : PLift (Nat.Prime 9170881) := ⟨certify 9170881 19 [2, 2, 2, 2, 2, 2, 3, 5, 41, 233] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp41.down, pp233.down, trivial⟩⟩
private def pp37537 : PLift (Nat.Prime 37537) := ⟨certify 37537 13 [2, 2, 2, 2, 2, 3, 17, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp17.down, pp23.down, trivial⟩⟩
private def pp9384251 : PLift (Nat.Prime 9384251) := ⟨certify 9384251 2 [2, 5, 5, 5, 37537] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp5.down, pp37537.down, trivial⟩⟩
private def pp6301 : PLift (Nat.Prime 6301) := ⟨certify 6301 10 [2, 2, 3, 3, 5, 5, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp5.down, pp7.down, trivial⟩⟩
private def pp9753949 : PLift (Nat.Prime 9753949) := ⟨certify 9753949 2 [2, 2, 3, 3, 43, 6301] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp43.down, pp6301.down, trivial⟩⟩
private def pp49201 : PLift (Nat.Prime 49201) := ⟨certify 49201 7 [2, 2, 2, 2, 3, 5, 5, 41] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp41.down, trivial⟩⟩
private def pp10332211 : PLift (Nat.Prime 10332211) := ⟨certify 10332211 2 [2, 3, 5, 7, 49201] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp7.down, pp49201.down, trivial⟩⟩
private def pp10378063 : PLift (Nat.Prime 10378063) := ⟨certify 10378063 11 [2, 3, 3, 179, 3221] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp179.down, pp3221.down, trivial⟩⟩
private def pp10401361 : PLift (Nat.Prime 10401361) := ⟨certify 10401361 7 [2, 2, 2, 2, 3, 5, 19, 2281] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp19.down, pp2281.down, trivial⟩⟩
private def pp13171 : PLift (Nat.Prime 13171) := ⟨certify 13171 11 [2, 3, 5, 439] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp439.down, trivial⟩⟩
private def pp10510459 : PLift (Nat.Prime 10510459) := ⟨certify 10510459 3 [2, 3, 7, 19, 13171] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp19.down, pp13171.down, trivial⟩⟩
private def pp1163 : PLift (Nat.Prime 1163) := ⟨certify 1163 5 [2, 7, 83] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp83.down, trivial⟩⟩
private def pp48847 : PLift (Nat.Prime 48847) := ⟨certify 48847 3 [2, 3, 7, 1163] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp1163.down, trivial⟩⟩
private def pp10746341 : PLift (Nat.Prime 10746341) := ⟨certify 10746341 3 [2, 2, 5, 11, 48847] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp11.down, pp48847.down, trivial⟩⟩
private def pp11106421 : PLift (Nat.Prime 11106421) := ⟨certify 11106421 2 [2, 2, 3, 5, 13, 29, 491] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp13.down, pp29.down, pp491.down, trivial⟩⟩
private def pp12207031 : PLift (Nat.Prime 12207031) := ⟨certify 12207031 6 [2, 3, 5, 11, 71, 521] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp11.down, pp71.down, pp521.down, trivial⟩⟩
private def pp12705841 : PLift (Nat.Prime 12705841) := ⟨certify 12705841 13 [2, 2, 2, 2, 3, 3, 5, 7, 2521] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp2521.down, trivial⟩⟩
private def pp13264529 : PLift (Nat.Prime 13264529) := ⟨certify 13264529 3 [2, 2, 2, 2, 31, 47, 569] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp31.down, pp47.down, pp569.down, trivial⟩⟩
private def pp13503877 : PLift (Nat.Prime 13503877) := ⟨certify 13503877 2 [2, 2, 3, 1125323] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp1125323.down, trivial⟩⟩
private def pp14199121 : PLift (Nat.Prime 14199121) := ⟨certify 14199121 7 [2, 2, 2, 2, 3, 3, 5, 13, 37, 41] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp13.down, pp37.down, pp41.down, trivial⟩⟩
private def pp14668471 : PLift (Nat.Prime 14668471) := ⟨certify 14668471 3 [2, 3, 3, 5, 349, 467] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp349.down, pp467.down, trivial⟩⟩
private def pp15290753 : PLift (Nat.Prime 15290753) := ⟨certify 15290753 3 [2, 2, 2, 2, 2, 2, 2, 17, 7027] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp17.down, pp7027.down, trivial⟩⟩
private def pp15778423 : PLift (Nat.Prime 15778423) := ⟨certify 15778423 3 [2, 3, 3, 3, 11, 101, 263] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp11.down, pp101.down, pp263.down, trivial⟩⟩
private def pp15790321 : PLift (Nat.Prime 15790321) := ⟨certify 15790321 19 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp13.down, pp241.down, trivial⟩⟩
private def pp15894979 : PLift (Nat.Prime 15894979) := ⟨certify 15894979 3 [2, 3, 11, 23, 37, 283] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp11.down, pp23.down, pp37.down, pp283.down, trivial⟩⟩
private def pp160627 : PLift (Nat.Prime 160627) := ⟨certify 160627 2 [2, 3, 19, 1409] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp19.down, pp1409.down, trivial⟩⟩
private def pp17347717 : PLift (Nat.Prime 17347717) := ⟨certify 17347717 2 [2, 2, 3, 3, 3, 160627] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp160627.down, trivial⟩⟩
private def pp17884211 : PLift (Nat.Prime 17884211) := ⟨certify 17884211 2 [2, 5, 31, 31, 1861] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp31.down, pp31.down, pp1861.down, trivial⟩⟩
private def pp19218301 : PLift (Nat.Prime 19218301) := ⟨certify 19218301 2 [2, 2, 3, 5, 5, 29, 47, 47] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp29.down, pp47.down, pp47.down, trivial⟩⟩
private def pp19622651 : PLift (Nat.Prime 19622651) := ⟨certify 19622651 2 [2, 5, 5, 601, 653] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp601.down, pp653.down, trivial⟩⟩
private def pp28349 : PLift (Nat.Prime 28349) := ⟨certify 28349 2 [2, 2, 19, 373] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp19.down, pp373.down, trivial⟩⟩
private def pp20241187 : PLift (Nat.Prime 20241187) := ⟨certify 20241187 2 [2, 3, 7, 17, 28349] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp17.down, pp28349.down, trivial⟩⟩
private def pp351397 : PLift (Nat.Prime 351397) := ⟨certify 351397 2 [2, 2, 3, 3, 43, 227] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp43.down, pp227.down, trivial⟩⟩
private def pp20381027 : PLift (Nat.Prime 20381027) := ⟨certify 20381027 2 [2, 29, 351397] (by decide +kernel)
  ⟨pp2.down, pp29.down, pp351397.down, trivial⟩⟩
private def pp20394401 : PLift (Nat.Prime 20394401) := ⟨certify 20394401 3 [2, 2, 2, 2, 2, 5, 5, 13, 37, 53] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp5.down, pp13.down, pp37.down, pp53.down, trivial⟩⟩
private def pp21020917 : PLift (Nat.Prime 21020917) := ⟨certify 21020917 2 [2, 2, 3, 7, 19, 13171] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp19.down, pp13171.down, trivial⟩⟩
private def pp22366891 : PLift (Nat.Prime 22366891) := ⟨certify 22366891 3 [2, 3, 3, 5, 7, 13, 2731] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp13.down, pp2731.down, trivial⟩⟩
private def pp22406023 : PLift (Nat.Prime 22406023) := ⟨certify 22406023 5 [2, 3, 3, 263, 4733] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp263.down, pp4733.down, trivial⟩⟩
private def pp8069 : PLift (Nat.Prime 8069) := ⟨certify 8069 2 [2, 2, 2017] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2017.down, trivial⟩⟩
private def pp22996651 : PLift (Nat.Prime 22996651) := ⟨certify 22996651 2 [2, 3, 5, 5, 19, 8069] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp19.down, pp8069.down, trivial⟩⟩
private def pp25646167 : PLift (Nat.Prime 25646167) := ⟨certify 25646167 3 [2, 3, 3, 3, 7, 13, 17, 307] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp7.down, pp13.down, pp17.down, pp307.down, trivial⟩⟩
private def pp28792661 : PLift (Nat.Prime 28792661) := ⟨certify 28792661 2 [2, 2, 5, 13, 37, 41, 73] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp13.down, pp37.down, pp41.down, pp73.down, trivial⟩⟩
private def pp461 : PLift (Nat.Prime 461) := ⟨certify 461 2 [2, 2, 5, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp23.down, trivial⟩⟩
private def pp29499391 : PLift (Nat.Prime 29499391) := ⟨certify 29499391 3 [2, 3, 3, 3, 3, 5, 79, 461] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp5.down, pp79.down, pp461.down, trivial⟩⟩
private def pp29701387 : PLift (Nat.Prime 29701387) := ⟨certify 29701387 2 [2, 3, 3, 11, 11, 13, 1049] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp11.down, pp11.down, pp13.down, pp1049.down, trivial⟩⟩
private def pp32668561 : PLift (Nat.Prime 32668561) := ⟨certify 32668561 19 [2, 2, 2, 2, 3, 3, 5, 17, 17, 157] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp17.down, pp17.down, pp157.down, trivial⟩⟩
private def pp15073 : PLift (Nat.Prime 15073) := ⟨certify 15073 5 [2, 2, 2, 2, 2, 3, 157] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp157.down, trivial⟩⟩
private def pp60293 : PLift (Nat.Prime 60293) := ⟨certify 60293 2 [2, 2, 15073] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp15073.down, trivial⟩⟩
private def pp120587 : PLift (Nat.Prime 120587) := ⟨certify 120587 2 [2, 60293] (by decide +kernel)
  ⟨pp2.down, pp60293.down, trivial⟩⟩
private def pp37140797 : PLift (Nat.Prime 37140797) := ⟨certify 37140797 5 [2, 2, 7, 11, 120587] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp11.down, pp120587.down, trivial⟩⟩
private def pp39449441 : PLift (Nat.Prime 39449441) := ⟨certify 39449441 7 [2, 2, 2, 2, 2, 5, 79, 3121] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp79.down, pp3121.down, trivial⟩⟩
private def pp907 : PLift (Nat.Prime 907) := ⟨certify 907 2 [2, 3, 151] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp151.down, trivial⟩⟩
private def pp5443 : PLift (Nat.Prime 5443) := ⟨certify 5443 2 [2, 3, 907] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp907.down, trivial⟩⟩
private def pp43435141 : PLift (Nat.Prime 43435141) := ⟨certify 43435141 2 [2, 2, 3, 5, 7, 19, 5443] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp19.down, pp5443.down, trivial⟩⟩
private def pp45869891 : PLift (Nat.Prime 45869891) := ⟨certify 45869891 2 [2, 5, 11, 11, 167, 227] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp11.down, pp11.down, pp167.down, pp227.down, trivial⟩⟩
private def pp46499389 : PLift (Nat.Prime 46499389) := ⟨certify 46499389 2 [2, 2, 3, 13, 347, 859] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp13.down, pp347.down, pp859.down, trivial⟩⟩
private def pp48037081 : PLift (Nat.Prime 48037081) := ⟨certify 48037081 17 [2, 2, 2, 3, 5, 7, 13, 53, 83] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp13.down, pp53.down, pp83.down, trivial⟩⟩
private def pp150721 : PLift (Nat.Prime 150721) := ⟨certify 150721 31 [2, 2, 2, 2, 2, 2, 3, 5, 157] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp157.down, trivial⟩⟩
private def pp51245141 : PLift (Nat.Prime 51245141) := ⟨certify 51245141 2 [2, 2, 5, 17, 150721] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp17.down, pp150721.down, trivial⟩⟩
private def pp1567 : PLift (Nat.Prime 1567) := ⟨certify 1567 3 [2, 3, 3, 3, 29] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp29.down, trivial⟩⟩
private def pp9403 : PLift (Nat.Prime 9403) := ⟨certify 9403 3 [2, 3, 1567] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp1567.down, trivial⟩⟩
private def pp282091 : PLift (Nat.Prime 282091) := ⟨certify 282091 3 [2, 3, 5, 9403] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp9403.down, trivial⟩⟩
private def pp62060021 : PLift (Nat.Prime 62060021) := ⟨certify 62060021 2 [2, 2, 5, 11, 282091] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp11.down, pp282091.down, trivial⟩⟩
private def pp67987081 : PLift (Nat.Prime 67987081) := ⟨certify 67987081 19 [2, 2, 2, 3, 3, 3, 5, 7, 17, 23, 23] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp7.down, pp17.down, pp23.down, pp23.down, trivial⟩⟩
private def pp3109 : PLift (Nat.Prime 3109) := ⟨certify 3109 6 [2, 2, 3, 7, 37] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp37.down, trivial⟩⟩
private def pp88009573 : PLift (Nat.Prime 88009573) := ⟨certify 88009573 17 [2, 2, 3, 7, 337, 3109] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp337.down, pp3109.down, trivial⟩⟩
private def pp847727 : PLift (Nat.Prime 847727) := ⟨certify 847727 5 [2, 11, 11, 31, 113] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp11.down, pp31.down, pp113.down, trivial⟩⟩
private def pp93249971 : PLift (Nat.Prime 93249971) := ⟨certify 93249971 2 [2, 5, 11, 847727] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp11.down, pp847727.down, trivial⟩⟩
private def pp51853 : PLift (Nat.Prime 51853) := ⟨certify 51853 11 [2, 2, 3, 29, 149] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp29.down, pp149.down, trivial⟩⟩
private def pp93853931 : PLift (Nat.Prime 93853931) := ⟨certify 93853931 2 [2, 5, 181, 51853] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp181.down, pp51853.down, trivial⟩⟩
private def pp95483851 : PLift (Nat.Prime 95483851) := ⟨certify 95483851 12 [2, 3, 5, 5, 7, 7, 11, 1181] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp7.down, pp7.down, pp11.down, pp1181.down, trivial⟩⟩
private def pp49843 : PLift (Nat.Prime 49843) := ⟨certify 49843 2 [2, 3, 3, 3, 13, 71] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp13.down, pp71.down, trivial⟩⟩
private def pp104670301 : PLift (Nat.Prime 104670301) := ⟨certify 104670301 11 [2, 2, 3, 5, 5, 7, 49843] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp7.down, pp49843.down, trivial⟩⟩
private def pp74887 : PLift (Nat.Prime 74887) := ⟨certify 74887 3 [2, 3, 7, 1783] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp1783.down, trivial⟩⟩
private def pp1347967 : PLift (Nat.Prime 1347967) := ⟨certify 1347967 6 [2, 3, 3, 74887] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp74887.down, trivial⟩⟩
private def pp113229229 : PLift (Nat.Prime 113229229) := ⟨certify 113229229 10 [2, 2, 3, 7, 1347967] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp1347967.down, trivial⟩⟩
private def pp3257 : PLift (Nat.Prime 3257) := ⟨certify 3257 3 [2, 2, 2, 11, 37] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp11.down, pp37.down, trivial⟩⟩
private def pp19543 : PLift (Nat.Prime 19543) := ⟨certify 19543 3 [2, 3, 3257] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3257.down, trivial⟩⟩
private def pp1289839 : PLift (Nat.Prime 1289839) := ⟨certify 1289839 3 [2, 3, 11, 19543] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp11.down, pp19543.down, trivial⟩⟩
private def pp116085511 : PLift (Nat.Prime 116085511) := ⟨certify 116085511 3 [2, 3, 3, 5, 1289839] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp1289839.down, trivial⟩⟩
private def pp127159831 : PLift (Nat.Prime 127159831) := ⟨certify 127159831 6 [2, 3, 3, 5, 7, 17, 31, 383] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp17.down, pp31.down, pp383.down, trivial⟩⟩
private def pp3049 : PLift (Nat.Prime 3049) := ⟨certify 3049 11 [2, 2, 2, 3, 127] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp127.down, trivial⟩⟩
private def pp133338869 : PLift (Nat.Prime 133338869) := ⟨certify 133338869 2 [2, 2, 13, 29, 29, 3049] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp13.down, pp29.down, pp29.down, pp3049.down, trivial⟩⟩
private def pp15601 : PLift (Nat.Prime 15601) := ⟨certify 15601 23 [2, 2, 2, 2, 3, 5, 5, 13] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp13.down, trivial⟩⟩
private def pp93607 : PLift (Nat.Prime 93607) := ⟨certify 93607 3 [2, 3, 15601] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp15601.down, trivial⟩⟩
private def pp150332843 : PLift (Nat.Prime 150332843) := ⟨certify 150332843 2 [2, 11, 73, 93607] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp73.down, pp93607.down, trivial⟩⟩
private def pp762737 : PLift (Nat.Prime 762737) := ⟨certify 762737 3 [2, 2, 2, 2, 13, 19, 193] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp13.down, pp19.down, pp193.down, trivial⟩⟩
private def pp160174771 : PLift (Nat.Prime 160174771) := ⟨certify 160174771 3 [2, 3, 5, 7, 762737] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp7.down, pp762737.down, trivial⟩⟩
private def pp7331 : PLift (Nat.Prime 7331) := ⟨certify 7331 2 [2, 5, 733] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp733.down, trivial⟩⟩
private def pp43987 : PLift (Nat.Prime 43987) := ⟨certify 43987 2 [2, 3, 7331] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7331.down, trivial⟩⟩
private def pp175949 : PLift (Nat.Prime 175949) := ⟨certify 175949 2 [2, 2, 43987] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp43987.down, trivial⟩⟩
private def pp160465489 : PLift (Nat.Prime 160465489) := ⟨certify 160465489 17 [2, 2, 2, 2, 3, 19, 175949] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp19.down, pp175949.down, trivial⟩⟩
private def pp8501 : PLift (Nat.Prime 8501) := ⟨certify 8501 7 [2, 2, 5, 5, 5, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp5.down, pp5.down, pp17.down, trivial⟩⟩
private def pp164511353 : PLift (Nat.Prime 164511353) := ⟨certify 164511353 3 [2, 2, 2, 41, 59, 8501] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp41.down, pp59.down, pp8501.down, trivial⟩⟩
private def pp168820969 : PLift (Nat.Prime 168820969) := ⟨certify 168820969 13 [2, 2, 2, 3, 73, 167, 577] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp73.down, pp167.down, pp577.down, trivial⟩⟩
private def pp173707 : PLift (Nat.Prime 173707) := ⟨certify 173707 2 [2, 3, 13, 17, 131] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp13.down, pp17.down, pp131.down, trivial⟩⟩
private def pp189340631 : PLift (Nat.Prime 189340631) := ⟨certify 189340631 7 [2, 5, 109, 173707] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp109.down, pp173707.down, trivial⟩⟩
private def pp195019441 : PLift (Nat.Prime 195019441) := ⟨certify 195019441 13 [2, 2, 2, 2, 3, 5, 7, 11, 61, 173] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp11.down, pp61.down, pp173.down, trivial⟩⟩
private def pp201252871 : PLift (Nat.Prime 201252871) := ⟨certify 201252871 33 [2, 3, 3, 3, 5, 7, 13, 8191] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp7.down, pp13.down, pp8191.down, trivial⟩⟩
private def pp52951 : PLift (Nat.Prime 52951) := ⟨certify 52951 3 [2, 3, 5, 5, 353] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp353.down, trivial⟩⟩
private def pp208097431 : PLift (Nat.Prime 208097431) := ⟨certify 208097431 6 [2, 3, 5, 131, 52951] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp131.down, pp52951.down, trivial⟩⟩
private def pp1373 : PLift (Nat.Prime 1373) := ⟨certify 1373 2 [2, 2, 7, 7, 7] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp7.down, pp7.down, trivial⟩⟩
private def pp240813217 : PLift (Nat.Prime 240813217) := ⟨certify 240813217 10 [2, 2, 2, 2, 2, 3, 3, 3, 7, 29, 1373] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp7.down, pp29.down, pp1373.down, trivial⟩⟩
private def pp262209281 : PLift (Nat.Prime 262209281) := ⟨certify 262209281 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 127, 1613] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp127.down, pp1613.down, trivial⟩⟩
private def pp305175781 : PLift (Nat.Prime 305175781) := ⟨certify 305175781 6 [2, 2, 3, 3, 5, 7, 13, 31, 601] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp13.down, pp31.down, pp601.down, trivial⟩⟩
private def pp977 : PLift (Nat.Prime 977) := ⟨certify 977 3 [2, 2, 2, 2, 61] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp61.down, trivial⟩⟩
private def pp13259 : PLift (Nat.Prime 13259) := ⟨certify 13259 6 [2, 7, 947] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp947.down, trivial⟩⟩
private def pp310897033 : PLift (Nat.Prime 310897033) := ⟨certify 310897033 5 [2, 2, 2, 3, 977, 13259] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp977.down, pp13259.down, trivial⟩⟩
private def pp398137391 : PLift (Nat.Prime 398137391) := ⟨certify 398137391 7 [2, 5, 7, 37, 347, 443] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp37.down, pp347.down, pp443.down, trivial⟩⟩
private def pp407865361 : PLift (Nat.Prime 407865361) := ⟨certify 407865361 11 [2, 2, 2, 2, 3, 5, 7, 17, 14281] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp7.down, pp17.down, pp14281.down, trivial⟩⟩
private def pp1229 : PLift (Nat.Prime 1229) := ⟨certify 1229 2 [2, 2, 307] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp307.down, trivial⟩⟩
private def pp36871 : PLift (Nat.Prime 36871) := ⟨certify 36871 15 [2, 3, 5, 1229] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp1229.down, trivial⟩⟩
private def pp466344409 : PLift (Nat.Prime 466344409) := ⟨certify 466344409 7 [2, 2, 2, 3, 17, 31, 36871] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp17.down, pp31.down, pp36871.down, trivial⟩⟩
private def pp604842197 : PLift (Nat.Prime 604842197) := ⟨certify 604842197 2 [2, 2, 7, 131, 269, 613] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp131.down, pp269.down, pp613.down, trivial⟩⟩
private def pp1039 : PLift (Nat.Prime 1039) := ⟨certify 1039 3 [2, 3, 173] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp173.down, trivial⟩⟩
private def pp616318177 : PLift (Nat.Prime 616318177) := ⟨certify 616318177 5 [2, 2, 2, 2, 2, 3, 37, 167, 1039] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp37.down, pp167.down, pp1039.down, trivial⟩⟩
private def pp656276671 : PLift (Nat.Prime 656276671) := ⟨certify 656276671 3 [2, 3, 3, 5, 7, 17, 29, 2113] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp17.down, pp29.down, pp2113.down, trivial⟩⟩
private def pp715827883 : PLift (Nat.Prime 715827883) := ⟨certify 715827883 5 [2, 3, 7, 11, 31, 151, 331] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp11.down, pp31.down, pp151.down, pp331.down, trivial⟩⟩
private def pp17393 : PLift (Nat.Prime 17393) := ⟨certify 17393 3 [2, 2, 2, 2, 1087] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp1087.down, trivial⟩⟩
private def pp1531 : PLift (Nat.Prime 1531) := ⟨certify 1531 2 [2, 3, 3, 5, 17] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp17.down, trivial⟩⟩
private def pp53257367 : PLift (Nat.Prime 53257367) := ⟨certify 53257367 5 [2, 1531, 17393] (by decide +kernel)
  ⟨pp2.down, pp1531.down, pp17393.down, trivial⟩⟩
private def pp745603139 : PLift (Nat.Prime 745603139) := ⟨certify 745603139 2 [2, 7, 53257367] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp53257367.down, trivial⟩⟩
private def pp2957 : PLift (Nat.Prime 2957) := ⟨certify 2957 2 [2, 2, 739] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp739.down, trivial⟩⟩
private def pp607 : PLift (Nat.Prime 607) := ⟨certify 607 3 [2, 3, 101] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp101.down, trivial⟩⟩
private def pp778986167 : PLift (Nat.Prime 778986167) := ⟨certify 778986167 5 [2, 7, 31, 607, 2957] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp31.down, pp607.down, pp2957.down, trivial⟩⟩
private def pp126311 : PLift (Nat.Prime 126311) := ⟨certify 126311 23 [2, 5, 17, 743] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp17.down, pp743.down, trivial⟩⟩
private def pp875335231 : PLift (Nat.Prime 875335231) := ⟨certify 875335231 7 [2, 3, 3, 5, 7, 11, 126311] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp11.down, pp126311.down, trivial⟩⟩
private def pp903870199 : PLift (Nat.Prime 903870199) := ⟨certify 903870199 3 [2, 3, 3, 3, 7, 11, 181, 1201] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp7.down, pp11.down, pp181.down, pp1201.down, trivial⟩⟩
private def pp917087137 : PLift (Nat.Prime 917087137) := ⟨certify 917087137 5 [2, 2, 2, 2, 2, 3, 7, 7, 19, 31, 331] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, pp7.down, pp19.down, pp31.down, pp331.down, trivial⟩⟩
private def pp96581 : PLift (Nat.Prime 96581) := ⟨certify 96581 2 [2, 2, 5, 11, 439] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp11.down, pp439.down, trivial⟩⟩
private def pp989955251 : PLift (Nat.Prime 989955251) := ⟨certify 989955251 2 [2, 5, 5, 5, 41, 96581] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp5.down, pp5.down, pp41.down, pp96581.down, trivial⟩⟩
private def pp1001523179 : PLift (Nat.Prime 1001523179) := ⟨certify 1001523179 2 [2, 23, 29, 37, 103, 197] (by decide +kernel)
  ⟨pp2.down, pp23.down, pp29.down, pp37.down, pp103.down, pp197.down, trivial⟩⟩
private def pp1137318733 : PLift (Nat.Prime 1137318733) := ⟨certify 1137318733 2 [2, 2, 3, 3, 3, 3, 3, 3, 3, 11, 53, 223] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp3.down, pp3.down, pp3.down, pp3.down, pp11.down, pp53.down, pp223.down, trivial⟩⟩
private def pp43052731 : PLift (Nat.Prime 43052731) := ⟨certify 43052731 2 [2, 3, 5, 7, 439, 467] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp7.down, pp439.down, pp467.down, trivial⟩⟩
private def pp1205476469 : PLift (Nat.Prime 1205476469) := ⟨certify 1205476469 2 [2, 2, 7, 43052731] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp43052731.down, trivial⟩⟩
private def pp9391 : PLift (Nat.Prime 9391) := ⟨certify 9391 3 [2, 3, 5, 313] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp313.down, trivial⟩⟩
private def pp206603 : PLift (Nat.Prime 206603) := ⟨certify 206603 2 [2, 11, 9391] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp9391.down, trivial⟩⟩
private def pp2479237 : PLift (Nat.Prime 2479237) := ⟨certify 2479237 2 [2, 2, 3, 206603] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp206603.down, trivial⟩⟩
private def pp1214826131 : PLift (Nat.Prime 1214826131) := ⟨certify 1214826131 2 [2, 5, 7, 7, 2479237] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp7.down, pp2479237.down, trivial⟩⟩
private def pp1394714501 : PLift (Nat.Prime 1394714501) := ⟨certify 1394714501 2 [2, 2, 5, 5, 5, 97, 149, 193] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp5.down, pp5.down, pp97.down, pp149.down, pp193.down, trivial⟩⟩
private def pp2147483647 : PLift (Nat.Prime 2147483647) := ⟨certify 2147483647 7 [2, 3, 3, 7, 11, 31, 151, 331] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp7.down, pp11.down, pp31.down, pp151.down, pp331.down, trivial⟩⟩
private def pp13627 : PLift (Nat.Prime 13627) := ⟨certify 13627 2 [2, 3, 3, 757] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp757.down, trivial⟩⟩
private def pp2413941289 : PLift (Nat.Prime 2413941289) := ⟨certify 2413941289 34 [2, 2, 2, 3, 11, 11, 61, 13627] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp11.down, pp11.down, pp61.down, pp13627.down, trivial⟩⟩
private def pp4297 : PLift (Nat.Prime 4297) := ⟨certify 4297 5 [2, 2, 2, 3, 179] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp179.down, trivial⟩⟩
private def pp2664097031 : PLift (Nat.Prime 2664097031) := ⟨certify 2664097031 7 [2, 5, 7, 17, 521, 4297] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp17.down, pp521.down, pp4297.down, trivial⟩⟩
private def pp15923 : PLift (Nat.Prime 15923) := ⟨certify 15923 2 [2, 19, 419] (by decide +kernel)
  ⟨pp2.down, pp19.down, pp419.down, trivial⟩⟩
private def pp31847 : PLift (Nat.Prime 31847) := ⟨certify 31847 5 [2, 15923] (by decide +kernel)
  ⟨pp2.down, pp15923.down, trivial⟩⟩
private def pp2767631689 : PLift (Nat.Prime 2767631689) := ⟨certify 2767631689 29 [2, 2, 2, 3, 3, 17, 71, 31847] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp17.down, pp71.down, pp31847.down, trivial⟩⟩
private def pp7937 : PLift (Nat.Prime 7937) := ⟨certify 7937 3 [2, 2, 2, 2, 2, 2, 2, 2, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp31.down, trivial⟩⟩
private def pp643 : PLift (Nat.Prime 643) := ⟨certify 643 11 [2, 3, 107] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp107.down, trivial⟩⟩
private def pp2919196853 : PLift (Nat.Prime 2919196853) := ⟨certify 2919196853 3 [2, 2, 11, 13, 643, 7937] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp11.down, pp13.down, pp643.down, pp7937.down, trivial⟩⟩
private def pp3158528101 : PLift (Nat.Prime 3158528101) := ⟨certify 3158528101 2 [2, 2, 3, 5, 5, 7, 13, 127, 911] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp7.down, pp13.down, pp127.down, pp911.down, trivial⟩⟩
private def pp23971 : PLift (Nat.Prime 23971) := ⟨certify 23971 10 [2, 3, 5, 17, 47] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp17.down, pp47.down, trivial⟩⟩
private def pp96171653 : PLift (Nat.Prime 96171653) := ⟨certify 96171653 2 [2, 2, 17, 59, 23971] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp17.down, pp59.down, pp23971.down, trivial⟩⟩
private def pp3462179509 : PLift (Nat.Prime 3462179509) := ⟨certify 3462179509 2 [2, 2, 3, 3, 96171653] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp96171653.down, trivial⟩⟩
private def pp4097920381 : PLift (Nat.Prime 4097920381) := ⟨certify 4097920381 2 [2, 2, 3, 5, 17, 19, 19, 31, 359] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp17.down, pp19.down, pp19.down, pp31.down, pp359.down, trivial⟩⟩
private def pp21589 : PLift (Nat.Prime 21589) := ⟨certify 21589 2 [2, 2, 3, 7, 257] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp257.down, trivial⟩⟩
private def pp4189129561 : PLift (Nat.Prime 4189129561) := ⟨certify 4189129561 13 [2, 2, 2, 3, 3, 5, 7, 7, 11, 21589] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp7.down, pp11.down, pp21589.down, trivial⟩⟩
private def pp6917 : PLift (Nat.Prime 6917) := ⟨certify 6917 2 [2, 2, 7, 13, 19] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp13.down, pp19.down, trivial⟩⟩
private def pp4802611441 : PLift (Nat.Prime 4802611441) := ⟨certify 4802611441 29 [2, 2, 2, 2, 3, 5, 11, 263, 6917] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp11.down, pp263.down, pp6917.down, trivial⟩⟩
private def pp6566760001 : PLift (Nat.Prime 6566760001) := ⟨certify 6566760001 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 17, 29, 37] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp5.down, pp5.down, pp5.down, pp17.down, pp29.down, pp37.down, trivial⟩⟩
private def pp352489 : PLift (Nat.Prime 352489) := ⟨certify 352489 43 [2, 2, 2, 3, 19, 773] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp19.down, pp773.down, trivial⟩⟩
private def pp6807972547 : PLift (Nat.Prime 6807972547) := ⟨certify 6807972547 2 [2, 3, 3, 29, 37, 352489] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp29.down, pp37.down, pp352489.down, trivial⟩⟩
private def pp1366861 : PLift (Nat.Prime 1366861) := ⟨certify 1366861 6 [2, 2, 3, 5, 11, 19, 109] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp11.down, pp19.down, pp109.down, trivial⟩⟩
private def pp21869777 : PLift (Nat.Prime 21869777) := ⟨certify 21869777 3 [2, 2, 2, 2, 1366861] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp1366861.down, trivial⟩⟩
private def pp568614203 : PLift (Nat.Prime 568614203) := ⟨certify 568614203 2 [2, 13, 21869777] (by decide +kernel)
  ⟨pp2.down, pp13.down, pp21869777.down, trivial⟩⟩
private def pp7960598843 : PLift (Nat.Prime 7960598843) := ⟨certify 7960598843 2 [2, 7, 568614203] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp568614203.down, trivial⟩⟩
private def pp3593 : PLift (Nat.Prime 3593) := ⟨certify 3593 3 [2, 2, 2, 449] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp449.down, trivial⟩⟩
private def pp647 : PLift (Nat.Prime 647) := ⟨certify 647 5 [2, 17, 19] (by decide +kernel)
  ⟨pp2.down, pp17.down, pp19.down, trivial⟩⟩
private def pp13948027 : PLift (Nat.Prime 13948027) := ⟨certify 13948027 3 [2, 3, 647, 3593] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp647.down, pp3593.down, trivial⟩⟩
private def pp11018941331 : PLift (Nat.Prime 11018941331) := ⟨certify 11018941331 2 [2, 5, 79, 13948027] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp79.down, pp13948027.down, trivial⟩⟩
private def pp203773061 : PLift (Nat.Prime 203773061) := ⟨certify 203773061 10 [2, 2, 5, 37, 509, 541] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp37.down, pp509.down, pp541.down, trivial⟩⟩
private def pp11411291417 : PLift (Nat.Prime 11411291417) := ⟨certify 11411291417 3 [2, 2, 2, 7, 203773061] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp7.down, pp203773061.down, trivial⟩⟩
private def pp274517 : PLift (Nat.Prime 274517) := ⟨certify 274517 2 [2, 2, 11, 17, 367] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp11.down, pp17.down, pp367.down, trivial⟩⟩
private def pp11898664849 : PLift (Nat.Prime 11898664849) := ⟨certify 11898664849 13 [2, 2, 2, 2, 3, 3, 7, 43, 274517] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp7.down, pp43.down, pp274517.down, trivial⟩⟩
private def pp12936304421 : PLift (Nat.Prime 12936304421) := ⟨certify 12936304421 2 [2, 2, 5, 13, 13, 41, 277, 337] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp13.down, pp13.down, pp41.down, pp277.down, pp337.down, trivial⟩⟩
private def pp1607 : PLift (Nat.Prime 1607) := ⟨certify 1607 5 [2, 11, 73] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp73.down, trivial⟩⟩
private def pp1433 : PLift (Nat.Prime 1433) := ⟨certify 1433 3 [2, 2, 2, 179] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp179.down, trivial⟩⟩
private def pp13080080081 : PLift (Nat.Prime 13080080081) := ⟨certify 13080080081 3 [2, 2, 2, 2, 5, 71, 1433, 1607] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp5.down, pp71.down, pp1433.down, pp1607.down, trivial⟩⟩
private def pp16148168401 : PLift (Nat.Prime 16148168401) := ⟨certify 16148168401 22 [2, 2, 2, 2, 3, 5, 5, 7, 13, 19, 43, 181] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp7.down, pp13.down, pp19.down, pp43.down, pp181.down, trivial⟩⟩
private def pp638147 : PLift (Nat.Prime 638147) := ⟨certify 638147 5 [2, 17, 137, 137] (by decide +kernel)
  ⟨pp2.down, pp17.down, pp137.down, pp137.down, trivial⟩⟩
private def pp16591823 : PLift (Nat.Prime 16591823) := ⟨certify 16591823 5 [2, 13, 638147] (by decide +kernel)
  ⟨pp2.down, pp13.down, pp638147.down, trivial⟩⟩
private def pp232285523 : PLift (Nat.Prime 232285523) := ⟨certify 232285523 2 [2, 7, 16591823] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp16591823.down, trivial⟩⟩
private def pp17189128703 : PLift (Nat.Prime 17189128703) := ⟨certify 17189128703 5 [2, 37, 232285523] (by decide +kernel)
  ⟨pp2.down, pp37.down, pp232285523.down, trivial⟩⟩
private def pp4813 : PLift (Nat.Prime 4813) := ⟨certify 4813 2 [2, 2, 3, 401] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp401.down, trivial⟩⟩
private def pp683447 : PLift (Nat.Prime 683447) := ⟨certify 683447 5 [2, 71, 4813] (by decide +kernel)
  ⟨pp2.down, pp71.down, pp4813.down, trivial⟩⟩
private def pp20845133501 : PLift (Nat.Prime 20845133501) := ⟨certify 20845133501 2 [2, 2, 5, 5, 5, 61, 683447] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp5.down, pp5.down, pp5.down, pp61.down, pp683447.down, trivial⟩⟩
private def pp1193 : PLift (Nat.Prime 1193) := ⟨certify 1193 3 [2, 2, 2, 149] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp149.down, trivial⟩⟩
private def pp18257 : PLift (Nat.Prime 18257) := ⟨certify 18257 5 [2, 2, 2, 2, 7, 163] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp7.down, pp163.down, trivial⟩⟩
private def pp26136721201 : PLift (Nat.Prime 26136721201) := ⟨certify 26136721201 13 [2, 2, 2, 2, 3, 5, 5, 1193, 18257] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp1193.down, pp18257.down, trivial⟩⟩
private def pp52379047267 : PLift (Nat.Prime 52379047267) := ⟨certify 52379047267 2 [2, 3, 7, 13, 31, 61, 97, 523] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp13.down, pp31.down, pp61.down, pp97.down, pp523.down, trivial⟩⟩
private def pp86950696619 : PLift (Nat.Prime 86950696619) := ⟨certify 86950696619 2 [2, 41, 41, 167, 251, 617] (by decide +kernel)
  ⟨pp2.down, pp41.down, pp41.down, pp167.down, pp251.down, pp617.down, trivial⟩⟩
private def pp153436090543 : PLift (Nat.Prime 153436090543) := ⟨certify 153436090543 3 [2, 3, 7, 37, 73, 751, 1801] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp37.down, pp73.down, pp751.down, pp1801.down, trivial⟩⟩
private def pp9781 : PLift (Nat.Prime 9781) := ⟨certify 9781 6 [2, 2, 3, 5, 163] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp5.down, pp163.down, trivial⟩⟩
private def pp332207361361 : PLift (Nat.Prime 332207361361) := ⟨certify 332207361361 13 [2, 2, 2, 2, 3, 3, 5, 7, 23, 293, 9781] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp23.down, pp293.down, pp9781.down, trivial⟩⟩
private def pp3541249 : PLift (Nat.Prime 3541249) := ⟨certify 3541249 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 29, 53] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp29.down, pp53.down, trivial⟩⟩
private def pp416450882401 : PLift (Nat.Prime 416450882401) := ⟨certify 416450882401 41 [2, 2, 2, 2, 2, 3, 5, 5, 7, 7, 3541249] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp7.down, pp7.down, pp3541249.down, trivial⟩⟩
private def pp1123 : PLift (Nat.Prime 1123) := ⟨certify 1123 2 [2, 3, 11, 17] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp11.down, pp17.down, trivial⟩⟩
private def pp246947 : PLift (Nat.Prime 246947) := ⟨certify 246947 2 [2, 7, 31, 569] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp31.down, pp569.down, trivial⟩⟩
private def pp5926729 : PLift (Nat.Prime 5926729) := ⟨certify 5926729 11 [2, 2, 2, 3, 246947] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp246947.down, trivial⟩⟩
private def pp465900166691 : PLift (Nat.Prime 465900166691) := ⟨certify 465900166691 2 [2, 5, 7, 1123, 5926729] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp7.down, pp1123.down, pp5926729.down, trivial⟩⟩
private def pp502628805631 : PLift (Nat.Prime 502628805631) := ⟨certify 502628805631 3 [2, 3, 3, 3, 5, 7, 89, 373, 8011] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp5.down, pp7.down, pp89.down, pp373.down, pp8011.down, trivial⟩⟩
private def pp3187 : PLift (Nat.Prime 3187) := ⟨certify 3187 2 [2, 3, 3, 3, 59] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp59.down, trivial⟩⟩
private def pp1988689 : PLift (Nat.Prime 1988689) := ⟨certify 1988689 11 [2, 2, 2, 2, 3, 13, 3187] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp13.down, pp3187.down, trivial⟩⟩
private def pp9295132387 : PLift (Nat.Prime 9295132387) := ⟨certify 9295132387 3 [2, 3, 19, 41, 1988689] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp19.down, pp41.down, pp1988689.down, trivial⟩⟩
private def pp836561914831 : PLift (Nat.Prime 836561914831) := ⟨certify 836561914831 6 [2, 3, 3, 5, 9295132387] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp9295132387.down, trivial⟩⟩
private def pp102451 : PLift (Nat.Prime 102451) := ⟨certify 102451 3 [2, 3, 5, 5, 683] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp5.down, pp5.down, pp683.down, trivial⟩⟩
private def pp3967 : PLift (Nat.Prime 3967) := ⟨certify 3967 6 [2, 3, 661] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp661.down, trivial⟩⟩
private def pp63473 : PLift (Nat.Prime 63473) := ⟨certify 63473 3 [2, 2, 2, 2, 3967] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3967.down, trivial⟩⟩
private def pp888623 : PLift (Nat.Prime 888623) := ⟨certify 888623 5 [2, 7, 63473] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp63473.down, trivial⟩⟩
private def pp1274564409623 : PLift (Nat.Prime 1274564409623) := ⟨certify 1274564409623 5 [2, 7, 102451, 888623] (by decide +kernel)
  ⟨pp2.down, pp7.down, pp102451.down, pp888623.down, trivial⟩⟩
private def pp71732389 : PLift (Nat.Prime 71732389) := ⟨certify 71732389 2 [2, 2, 3, 7, 13, 13, 31, 163] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp7.down, pp13.down, pp13.down, pp31.down, pp163.down, trivial⟩⟩
private def pp1855860368209 : PLift (Nat.Prime 1855860368209) := ⟨certify 1855860368209 19 [2, 2, 2, 2, 3, 7, 7, 11, 71732389] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, pp7.down, pp11.down, pp71732389.down, trivial⟩⟩
private def pp16369 : PLift (Nat.Prime 16369) := ⟨certify 16369 7 [2, 2, 2, 2, 3, 11, 31] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp11.down, pp31.down, trivial⟩⟩
private def pp1957650063931 : PLift (Nat.Prime 1957650063931) := ⟨certify 1957650063931 2 [2, 3, 3, 5, 11, 107, 1129, 16369] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp11.down, pp107.down, pp1129.down, pp16369.down, trivial⟩⟩
private def pp2141993519227 : PLift (Nat.Prime 2141993519227) := ⟨certify 2141993519227 2 [2, 3, 3, 11, 17, 71, 101, 88741] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp11.down, pp17.down, pp71.down, pp101.down, pp88741.down, trivial⟩⟩
private def pp8060489 : PLift (Nat.Prime 8060489) := ⟨certify 8060489 3 [2, 2, 2, 23, 71, 617] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp23.down, pp71.down, pp617.down, trivial⟩⟩
private def pp3203431780337 : PLift (Nat.Prime 3203431780337) := ⟨certify 3203431780337 3 [2, 2, 2, 2, 59, 421, 8060489] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp59.down, pp421.down, pp8060489.down, trivial⟩⟩
private def pp30187 : PLift (Nat.Prime 30187) := ⟨certify 30187 5 [2, 3, 3, 3, 13, 43] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp3.down, pp13.down, pp43.down, trivial⟩⟩
private def pp619256119 : PLift (Nat.Prime 619256119) := ⟨certify 619256119 3 [2, 3, 13, 263, 30187] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp13.down, pp263.down, pp30187.down, trivial⟩⟩
private def pp3937230404603 : PLift (Nat.Prime 3937230404603) := ⟨certify 3937230404603 5 [2, 11, 17, 17, 619256119] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp17.down, pp17.down, pp619256119.down, trivial⟩⟩
private def pp4432676798593 : PLift (Nat.Prime 4432676798593) := ⟨certify 4432676798593 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 43, 337, 5419] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp7.down, pp7.down, pp43.down, pp337.down, pp5419.down, trivial⟩⟩
private def pp15913 : PLift (Nat.Prime 15913) := ⟨certify 15913 5 [2, 2, 2, 3, 3, 13, 17] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp3.down, pp3.down, pp13.down, pp17.down, trivial⟩⟩
private def pp9613 : PLift (Nat.Prime 9613) := ⟨certify 9613 2 [2, 2, 3, 3, 3, 89] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp89.down, trivial⟩⟩
private def pp57679 : PLift (Nat.Prime 57679) := ⟨certify 57679 3 [2, 3, 9613] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp9613.down, trivial⟩⟩
private def pp576791 : PLift (Nat.Prime 576791) := ⟨certify 576791 13 [2, 5, 57679] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp57679.down, trivial⟩⟩
private def pp4534166740403 : PLift (Nat.Prime 4534166740403) := ⟨certify 4534166740403 2 [2, 13, 19, 15913, 576791] (by decide +kernel)
  ⟨pp2.down, pp13.down, pp19.down, pp15913.down, pp576791.down, trivial⟩⟩
private def pp3516001 : PLift (Nat.Prime 3516001) := ⟨certify 3516001 14 [2, 2, 2, 2, 2, 3, 5, 5, 5, 293] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp5.down, pp5.down, pp5.down, pp293.down, trivial⟩⟩
private def pp3671 : PLift (Nat.Prime 3671) := ⟨certify 3671 13 [2, 5, 367] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp367.down, trivial⟩⟩
private def pp77443438027 : PLift (Nat.Prime 77443438027) := ⟨certify 77443438027 3 [2, 3, 3671, 3516001] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3671.down, pp3516001.down, trivial⟩⟩
private def pp15798461357509 : PLift (Nat.Prime 15798461357509) := ⟨certify 15798461357509 6 [2, 2, 3, 17, 77443438027] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp17.down, pp77443438027.down, trivial⟩⟩
private def pp66947 : PLift (Nat.Prime 66947) := ⟨certify 66947 2 [2, 11, 17, 179] (by decide +kernel)
  ⟨pp2.down, pp11.down, pp17.down, pp179.down, trivial⟩⟩
private def pp1205047 : PLift (Nat.Prime 1205047) := ⟨certify 1205047 3 [2, 3, 3, 66947] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp66947.down, trivial⟩⟩
private def pp18944890940537 : PLift (Nat.Prime 18944890940537) := ⟨certify 18944890940537 3 [2, 2, 2, 11, 11, 109, 149, 1205047] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp11.down, pp11.down, pp109.down, pp149.down, pp1205047.down, trivial⟩⟩
private def pp3855937 : PLift (Nat.Prime 3855937) := ⟨certify 3855937 10 [2, 2, 2, 2, 2, 2, 3, 7, 19, 151] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp7.down, pp19.down, pp151.down, trivial⟩⟩
private def pp1811 : PLift (Nat.Prime 1811) := ⟨certify 1811 6 [2, 5, 181] (by decide +kernel)
  ⟨pp2.down, pp5.down, pp181.down, trivial⟩⟩
private def pp31479823396757 : PLift (Nat.Prime 31479823396757) := ⟨certify 31479823396757 2 [2, 2, 7, 7, 23, 1811, 3855937] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp7.down, pp7.down, pp23.down, pp1811.down, pp3855937.down, trivial⟩⟩
private def pp8620289 : PLift (Nat.Prime 8620289) := ⟨certify 8620289 3 [2, 2, 2, 2, 2, 2, 2, 2, 151, 223] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp151.down, pp223.down, trivial⟩⟩
private def pp2534364967 : PLift (Nat.Prime 2534364967) := ⟨certify 2534364967 3 [2, 3, 7, 7, 8620289] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp7.down, pp7.down, pp8620289.down, trivial⟩⟩
private def pp145295143558111 : PLift (Nat.Prime 145295143558111) := ⟨certify 145295143558111 7 [2, 3, 3, 5, 7, 7, 13, 2534364967] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp7.down, pp13.down, pp2534364967.down, trivial⟩⟩
private def pp900390125669581 : PLift (Nat.Prime 900390125669581) := ⟨certify 900390125669581 40 [2, 2, 3, 3, 5, 7, 13, 37, 59, 131, 167, 1151] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp5.down, pp7.down, pp13.down, pp37.down, pp59.down, pp131.down, pp167.down, pp1151.down, trivial⟩⟩
private def pp50544702849929377 : PLift (Nat.Prime 50544702849929377) := ⟨certify 50544702849929377 5 [2, 2, 2, 2, 2, 3, 11, 17, 61, 7321, 6304673] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp2.down, pp2.down, pp2.down, pp3.down, pp11.down, pp17.down, pp61.down, pp7321.down, pp6304673.down, trivial⟩⟩
private def pp2305843009213693951 : PLift (Nat.Prime 2305843009213693951) := ⟨certify 2305843009213693951 37 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by decide +kernel)
  ⟨pp2.down, pp3.down, pp3.down, pp5.down, pp5.down, pp7.down, pp11.down, pp13.down, pp31.down, pp41.down, pp61.down, pp151.down, pp331.down, pp1321.down, trivial⟩⟩
private def pp590077 : PLift (Nat.Prime 590077) := ⟨certify 590077 6 [2, 2, 3, 3, 37, 443] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp37.down, pp443.down, trivial⟩⟩
private def pp6115909044841454629 : PLift (Nat.Prime 6115909044841454629) := ⟨certify 6115909044841454629 14 [2, 2, 3, 3, 3, 7, 11, 19, 37, 590077, 1772893] (by decide +kernel)
  ⟨pp2.down, pp2.down, pp3.down, pp3.down, pp3.down, pp7.down, pp11.down, pp19.down, pp37.down, pp590077.down, pp1772893.down, trivial⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pick_prime (w : ℕ) : Nat.Prime (pick w) :=
  (branch (Nat.gcd w 7982833877568756187087050298403510936947455111203427160629153612862227688830302317316606763585915338307263282439532442287397697109665252348258393602169704963252212239958220360152984368770949877595466585898912449554310545050151406937775787393583615703224343908382513807936767147082176624798388035570782233198863505578799032500064448752544775069053050388718069509023391809249183438637490803980627738387828615796629949964751412631878890469476160418116390407273375334111561158678768461707743322359179486842139065961910775603508949665129351242730971854448723876377134663510656866668340546655977519841192138605589961237522460345953864155371057983854389404028080685907145767052810831292999389807944944457313832450907548174372211609725464681386578102120231006036803724499158378890114828918324154557568787659652703024228836264735116078376554744724386778826071868784416858586703277778762802575242612185407653613136882555249135409370614711684361357362482570244355712889888085739036719945954482951998077076952644462650230515647906707323211716240205447181530907486342115404286993344330057691258345719272573357834489868303348973807870643773385926359269920273743202707584270588893073423821705631816900188744850412396880329882724715323993525257268778754424134000013718889754427342670428091135195060792579702191413680044658870757837569205710109259000727380505714675175518011654869545787748658645141174392594716709317478020776071525093857763228078231893383910446580988841926028248116819273820267971468207236754928948467650168273138500351077123306076385861343018313003666732185981531576009483158089845177028860319632222994688227695251359085183578641345437425864658197119890649703203283818016416479929769971299518971076648370412307392367238857586827114150359902873868314320515535941183275089302185688776688216831816241331831484505909573541124701779878595180784804648012980524578106531884036588671923461010018082727786734891807961289520364482362553580918014042683429516156023933492520298657717458895852449829223995337224658952056400014265527093590341583185453096152599905522940181290020055000679807251913465509211530010311471083923075518385357595974704370720896966377871829522314805096129131776828707577422358972591249256560264399058582373910212519106119679152798304345035247234159707684310991779957541290647646284201762366628726618519551783142619950514447573121666955299365782260905898899031818411855139269870721400427264511593638895195776789732514625519117 != 1)
(branch (Nat.gcd w 4923791063810067643535401061063635589184980506250230218560063997182865789045005603563132556656695354039760588942342930900528747658530677829856548212063631791195320134857952101992810804097042377905826736344386737977746939764840846218870326292580465505218367454314051947213189800493272354253358947662564263661600785321813332475784720821382671753191619349052436478849927500977641541402299096758646284339023057623918745046485317764491964112089636468821813083995178991261787844139955796096587707200036413653568713361248445404025480542997004511685039356496312792976395158280961931541834525158282133456376370710657313016568675117660836282640518731084954971943644196190788085397178634786342491365890434948166135537319725839778167941500413456622320110700706131677509035678077590551022537617537965616117664048432405359973225322689439686166057241140835701162640768824235526197317916000829102527663417216285641503941382416438043504693848265215206542814374482714822411229200798977502569334027187308333722064939703007808877565448489034337763668438403195563735917283242397244897926006027458364257856380747116762988917664623853658369903754344423132952247114471637497545937461796239316153003068065517616191779414139156536189713769246620409489595327574562506937781513557984108742373082192336794882941523018313879230751432903009712257243818447917966347846197278275592128226539894279805657984409239368332274556876258207904875922264565789515104109407852897755738625744247287175564043147499536088127359220908875979294993745815641589901 != 1)
(branch (Nat.gcd w 13077452074628376353331255652045318253560493138341351549736834046703770826403961020927333994415592894761994456536945399291633861455769497802026799767469065438110059780709880021569411690503436339892514871560593338258278337009547986325540292918609229965704733564232465232478673086441671495667927265258631560861140336813489313382848952498746880516742011036273340913221327171895631056125750000387902267947704754786470021581043061381426879704504675750136559663931441935056434506061454672978867027539818687082392859410025578835030670253653657455513372580660164601049433850771413029201963914015748812701307853297717570148368828378928074691771304448348859713207908566877452870585009975603233674514097664007264317679876189370056599989753749558628909928471540531077426689492263399083703758087135579361508451207223825697719530596343970080439554406568351625870915966990310964348288557541219354418514404116921817019 != 1)
(branch (Nat.gcd w 26703965643017582745062691888623510372423905488659174940674325170967055587438819286844767655720000182925408698169877599327588893310924943607769164584202732599340476259891907523729602833203977970790101127365578164787896399091516511255270157002418362408121379545296898765135142617141929818983093387662142785522794240873488123417133087064879007166473593115845357869937632305251874951907042818953735664626742190144941066238302527439530982988913680844688122767562478859727011828621131283502731390698291928547202367347661443481 != 1)
(branch (Nat.gcd w 798784324717227618476558637411660311302350650077202827866052079913371340923085255854532634576621663769344476312346840915270938189981907867281749982195945329557341462060315794341103937689170904542274006167458756274743845166061451893557391723993704578935786951974043550535862432970883136682356260982982161 != 1)
(branch (Nat.gcd w 222719003963193325877767607512185671522189293389545712559594206029972880840840653606192026119211751130899647377741560200274925695218869368054022530552603310948538512287469617 != 1)
(branch (Nat.gcd w 2935489359124914762034165062593955165315086856995522192148455675080077008734809156710512579560821 != 1)
(branch (Nat.gcd w 712797883027760878949761816271185592367460634818231483 != 1)
(branch (Nat.gcd w 14102326116034468437419145269258249179 != 1)
(branch (Nat.gcd w 6115909044841454629 != 1)
pp6115909044841454629.down pp2305843009213693951.down) pp50544702849929377.down) (branch (Nat.gcd w 130822312567467375572658521491 != 1)
(branch (Nat.gcd w 900390125669581 != 1)
pp900390125669581.down pp145295143558111.down) pp31479823396757.down)) (branch (Nat.gcd w 1357076683265374994835659898070033680199 != 1)
(branch (Nat.gcd w 299300127446296128817442333 != 1)
(branch (Nat.gcd w 18944890940537 != 1)
pp18944890940537.down pp15798461357509.down) pp4534166740403.down) (branch (Nat.gcd w 17452469865198648131123579 != 1)
(branch (Nat.gcd w 4432676798593 != 1)
pp4432676798593.down pp3937230404603.down) pp3203431780337.down))) (branch (Nat.gcd w 4170669381124012601657582110837903679099279242799413580580920130086351999 != 1)
(branch (Nat.gcd w 7782130565406151493406314642501595433 != 1)
(branch (Nat.gcd w 4193273749854524227701337 != 1)
(branch (Nat.gcd w 2141993519227 != 1)
pp2141993519227.down pp1957650063931.down) pp1855860368209.down) (branch (Nat.gcd w 1066252043089659922818713 != 1)
(branch (Nat.gcd w 1274564409623 != 1)
pp1274564409623.down pp836561914831.down) pp502628805631.down)) (branch (Nat.gcd w 64456378987462395566192711702988851 != 1)
(branch (Nat.gcd w 194024535529239938305091 != 1)
(branch (Nat.gcd w 465900166691 != 1)
pp465900166691.down pp416450882401.down) pp332207361361.down) (branch (Nat.gcd w 153436090543 != 1)
pp153436090543.down pp86950696619.down)))) (branch (Nat.gcd w 15963561215684598533652236326942750229085033180705974876677583633260292633043387526734806316389882819564349809189 != 1)
(branch (Nat.gcd w 103609819454947646380831560609244170136924492692002293827981881 != 1)
(branch (Nat.gcd w 28537332858047619890941218552167 != 1)
(branch (Nat.gcd w 1369016555191580007667 != 1)
(branch (Nat.gcd w 52379047267 != 1)
pp52379047267.down pp26136721201.down) pp20845133501.down) (branch (Nat.gcd w 277572944962506713903 != 1)
(branch (Nat.gcd w 17189128703 != 1)
pp17189128703.down pp16148168401.down) pp13080080081.down)) (branch (Nat.gcd w 1756480186413985508195941766893 != 1)
(branch (Nat.gcd w 153924750690115997429 != 1)
(branch (Nat.gcd w 12936304421 != 1)
pp12936304421.down pp11898664849.down) pp11411291417.down) (branch (Nat.gcd w 11018941331 != 1)
pp11018941331.down pp7960598843.down))) (branch (Nat.gcd w 12760958060465002655847541552495239592929613069499915866363 != 1)
(branch (Nat.gcd w 214707092607551966038490630227 != 1)
(branch (Nat.gcd w 44706321809545692547 != 1)
(branch (Nat.gcd w 6807972547 != 1)
pp6807972547.down pp6566760001.down) pp4802611441.down) (branch (Nat.gcd w 17166719406671482741 != 1)
(branch (Nat.gcd w 4189129561 != 1)
pp4189129561.down pp4097920381.down) pp3462179509.down)) (branch (Nat.gcd w 25518575167820639862115922417 != 1)
(branch (Nat.gcd w 9220365292551266153 != 1)
(branch (Nat.gcd w 3158528101 != 1)
pp3158528101.down pp2919196853.down) pp2767631689.down) (branch (Nat.gcd w 2664097031 != 1)
pp2664097031.down pp2413941289.down))))) (branch (Nat.gcd w 165603525584069976967219104245890779728840573867412948730673546942787096069301331140218124488722278565922113728068802703901702552779193602878017485566237512719800895222243316126793891040823616434156900967 != 1)
(branch (Nat.gcd w 2084372607119212397764638859112092699560628117668544158895123893937138991950031933425234695229706186483514509 != 1)
(branch (Nat.gcd w 4996101370622990683017199280101657451480923045816218331 != 1)
(branch (Nat.gcd w 3638558038840604703665156257 != 1)
(branch (Nat.gcd w 2995126583131265147 != 1)
(branch (Nat.gcd w 2147483647 != 1)
pp2147483647.down pp1394714501.down) pp1214826131.down) (branch (Nat.gcd w 1371010970384393777 != 1)
(branch (Nat.gcd w 1205476469 != 1)
pp1205476469.down pp1137318733.down) pp1001523179.down)) (branch (Nat.gcd w 820601362003200024661261013 != 1)
(branch (Nat.gcd w 907875226897706387 != 1)
(branch (Nat.gcd w 989955251 != 1)
pp989955251.down pp917087137.down) pp903870199.down) (branch (Nat.gcd w 681874036436749577 != 1)
(branch (Nat.gcd w 875335231 != 1)
pp875335231.down pp778986167.down) pp745603139.down))) (branch (Nat.gcd w 33309355831276037739003989762192771035323036451589633 != 1)
(branch (Nat.gcd w 289534655833360188217270261 != 1)
(branch (Nat.gcd w 469781140064217493 != 1)
(branch (Nat.gcd w 715827883 != 1)
pp715827883.down pp656276671.down) pp616318177.down) (branch (Nat.gcd w 282064776898226573 != 1)
(branch (Nat.gcd w 604842197 != 1)
pp604842197.down pp466344409.down) pp407865361.down)) (branch (Nat.gcd w 37774576869769453504790243 != 1)
(branch (Nat.gcd w 123779733588260903 != 1)
(branch (Nat.gcd w 398137391 != 1)
pp398137391.down pp310897033.down) pp305175781.down) (branch (Nat.gcd w 262209281 != 1)
pp262209281.down pp240813217.down)))) (branch (Nat.gcd w 2813773460434338995577124503295423882733392306541491620744770046107384006918312747375712661 != 1)
(branch (Nat.gcd w 42948974011057664030227341782035671972386947302247 != 1)
(branch (Nat.gcd w 8167454253186398693829841 != 1)
(branch (Nat.gcd w 41880205436474401 != 1)
(branch (Nat.gcd w 208097431 != 1)
pp208097431.down pp201252871.down) pp195019441.down) (branch (Nat.gcd w 31964668796491439 != 1)
(branch (Nat.gcd w 189340631 != 1)
pp189340631.down pp168820969.down) pp164511353.down)) (branch (Nat.gcd w 3863933347944273755778017 != 1)
(branch (Nat.gcd w 25702522953978019 != 1)
(branch (Nat.gcd w 160465489 != 1)
pp160465489.down pp160174771.down) pp150332843.down) (branch (Nat.gcd w 133338869 != 1)
pp133338869.down pp127159831.down))) (branch (Nat.gcd w 1149717494806353432647686161418644342727666958869 != 1)
(branch (Nat.gcd w 1375815001769414147636719 != 1)
(branch (Nat.gcd w 13144272908601019 != 1)
(branch (Nat.gcd w 116085511 != 1)
pp116085511.down pp113229229.down) pp104670301.down) (branch (Nat.gcd w 8961534763368281 != 1)
(branch (Nat.gcd w 95483851 != 1)
pp95483851.down pp93853931.down) pp93249971.down)) (branch (Nat.gcd w 371337002528130525634673 != 1)
(branch (Nat.gcd w 5983513968326413 != 1)
(branch (Nat.gcd w 88009573 != 1)
pp88009573.down pp67987081.down) pp62060021.down) (branch (Nat.gcd w 51245141 != 1)
pp51245141.down pp48037081.down)))))) (branch (Nat.gcd w 9981824317052155167450424469273501470713367979563489309549370662638649898137168631538586752554662741250440409961653505150207659950504865670873128587982516443075873805628567777953657119053490495242731754645688980227607741920374106514818666007882086156258069692630812727180718779898906734377924890413295502237981746112868115053 != 1)
(branch (Nat.gcd w 171722683499131809165650544689611507259725539927266639502872775775319812741343076498517561006666441022547439456064481072232928708292103894044232637771855521719410007614209 != 1)
(branch (Nat.gcd w 1478296981472375721895358201672557332777141834260240112778316026465017411048528833718548341 != 1)
(branch (Nat.gcd w 4434434736675322827868900594853808528180552023 != 1)
(branch (Nat.gcd w 92643763685515882085459 != 1)
(branch (Nat.gcd w 2132921904996599 != 1)
(branch (Nat.gcd w 46499389 != 1)
pp46499389.down pp45869891.down) pp43435141.down) (branch (Nat.gcd w 1465183679944477 != 1)
(branch (Nat.gcd w 39449441 != 1)
pp39449441.down pp37140797.down) pp32668561.down)) (branch (Nat.gcd w 25227347224245829928537 != 1)
(branch (Nat.gcd w 876172828355317 != 1)
(branch (Nat.gcd w 29701387 != 1)
pp29701387.down pp29499391.down) pp28792661.down) (branch (Nat.gcd w 589775951986717 != 1)
(branch (Nat.gcd w 25646167 != 1)
pp25646167.down pp22996651.down) pp22406023.down))) (branch (Nat.gcd w 77622558662800144273157775104873590079312453 != 1)
(branch (Nat.gcd w 9588887712725267395847 != 1)
(branch (Nat.gcd w 470172559259047 != 1)
(branch (Nat.gcd w 22366891 != 1)
pp22366891.down pp21020917.down) pp20394401.down) (branch (Nat.gcd w 412536178759049 != 1)
(branch (Nat.gcd w 20381027 != 1)
pp20381027.down pp20241187.down) pp19622651.down)) (branch (Nat.gcd w 5962482328449833648387 != 1)
(branch (Nat.gcd w 343704150145511 != 1)
(branch (Nat.gcd w 19218301 != 1)
pp19218301.down pp17884211.down) pp17347717.down) (branch (Nat.gcd w 15894979 != 1)
pp15894979.down pp15790321.down)))) (branch (Nat.gcd w 1751293665845508247910938896884642406826649580868434640900034565738658818856553 != 1)
(branch (Nat.gcd w 9000965177340988206596918843843605526347957 != 1)
(branch (Nat.gcd w 3538973530018024098449 != 1)
(branch (Nat.gcd w 241263968822519 != 1)
(branch (Nat.gcd w 15778423 != 1)
pp15778423.down pp15290753.down) pp14668471.down) (branch (Nat.gcd w 191743183492117 != 1)
(branch (Nat.gcd w 14199121 != 1)
pp14199121.down pp13503877.down) pp13264529.down)) (branch (Nat.gcd w 1722612505065878083891 != 1)
(branch (Nat.gcd w 155100594968071 != 1)
(branch (Nat.gcd w 12705841 != 1)
pp12705841.down pp12207031.down) pp11106421.down) (branch (Nat.gcd w 10746341 != 1)
pp10746341.down pp10510459.down))) (branch (Nat.gcd w 936247978394706503269196510774428474647587 != 1)
(branch (Nat.gcd w 1115320639314078605773 != 1)
(branch (Nat.gcd w 107945979743743 != 1)
(branch (Nat.gcd w 10401361 != 1)
pp10401361.down pp10378063.down) pp10332211.down) (branch (Nat.gcd w 91533505657199 != 1)
(branch (Nat.gcd w 9753949 != 1)
pp9753949.down pp9384251.down) pp9170881.down)) (branch (Nat.gcd w 613572947881210686049 != 1)
(branch (Nat.gcd w 77580934464259 != 1)
(branch (Nat.gcd w 8901019 != 1)
pp8901019.down pp8715961.down) pp7908811.down) (branch (Nat.gcd w 7792003 != 1)
pp7792003.down pp7415101.down))))) (branch (Nat.gcd w 1976439257170638918173391049672264722648094905714099574340849032808808430063981566809291946143515120471390249590165746556115928871737178626315462377 != 1)
(branch (Nat.gcd w 413722935544174525054844056757524046123924055985944639089201055018397515529 != 1)
(branch (Nat.gcd w 82798798891062599194820617562894561985607 != 1)
(branch (Nat.gcd w 313198531858089822523 != 1)
(branch (Nat.gcd w 46743140293819 != 1)
(branch (Nat.gcd w 6922921 != 1)
pp6922921.down pp6751939.down) pp6700417.down) (branch (Nat.gcd w 42002128720399 != 1)
(branch (Nat.gcd w 6662063 != 1)
pp6662063.down pp6304673.down) pp6294091.down)) (branch (Nat.gcd w 179056121989755679337 != 1)
(branch (Nat.gcd w 33215739843437 != 1)
(branch (Nat.gcd w 5885051 != 1)
pp5885051.down pp5644087.down) pp5390701.down) (branch (Nat.gcd w 5336717 != 1)
pp5336717.down pp5229043.down))) (branch (Nat.gcd w 7277929338188865089853459373289070648863 != 1)
(branch (Nat.gcd w 108396314429027198417 != 1)
(branch (Nat.gcd w 24612887743711 != 1)
(branch (Nat.gcd w 5104249 != 1)
pp5104249.down pp4822039.down) pp4404047.down) (branch (Nat.gcd w 17172712035961 != 1)
(branch (Nat.gcd w 4313591 != 1)
pp4313591.down pp3981071.down) pp3909799.down)) (branch (Nat.gcd w 55006347017236278691 != 1)
(branch (Nat.gcd w 14750248651711 != 1)
(branch (Nat.gcd w 3883669 != 1)
pp3883669.down pp3798019.down) pp3729181.down) (branch (Nat.gcd w 3500201 != 1)
pp3500201.down pp3409261.down)))) (branch (Nat.gcd w 76830231922488225688105640200884150811098032051795814819124050353451583 != 1)
(branch (Nat.gcd w 889459996760985913709995118946078730889 != 1)
(branch (Nat.gcd w 35416444546678261387 != 1)
(branch (Nat.gcd w 10904342977147 != 1)
(branch (Nat.gcd w 3348577 != 1)
pp3348577.down pp3256411.down) pp3247921.down) (branch (Nat.gcd w 8981580422449 != 1)
(branch (Nat.gcd w 3033169 != 1)
pp3033169.down pp2961121.down) pp2796203.down)) (branch (Nat.gcd w 17250554015183344411 != 1)
(branch (Nat.gcd w 7011904414831 != 1)
(branch (Nat.gcd w 2695351 != 1)
pp2695351.down pp2601481.down) pp2460181.down) (branch (Nat.gcd w 2384579 != 1)
pp2384579.down pp2099863.down))) (branch (Nat.gcd w 31641256857052959424210918635175457347 != 1)
(branch (Nat.gcd w 5944584329895811351 != 1)
(branch (Nat.gcd w 3295869053033 != 1)
(branch (Nat.gcd w 1824841 != 1)
pp1824841.down pp1806113.down) pp1803647.down) (branch (Nat.gcd w 3179082584773 != 1)
(branch (Nat.gcd w 1793161 != 1)
pp1793161.down pp1772893.down) pp1674289.down)) (branch (Nat.gcd w 4301968486207617733 != 1)
(branch (Nat.gcd w 2672579571457 != 1)
(branch (Nat.gcd w 1645747 != 1)
pp1645747.down pp1623931.down) pp1609669.down) (branch (Nat.gcd w 1395943 != 1)
pp1395943.down pp1307261.down))))))) (branch (Nat.gcd w 3124207424098003525363075261089176927255882106791536610518459621010241287522333926949978995056387606723145399974135952716835718943919375728672598953638060556839742532932116240055152555828645237139640744559630400753129093014298505270549524566722047689430456275051569864223761888615894991054140113858625832086938308993389226267558834419021993062780725135271898539770019741326414320581407310752544788395571042644245985302267112439780018318867245238946625136105188406347308221160704376209206658334808430692151 != 1)
(branch (Nat.gcd w 2028460857577087082787590350201539852759990038932679270226931243177286760810353982787952142837362294032685884021100985487896658192445527602422965614818493946446142168893304243105553640005129463777535743629110171963956663167160779785339993493551088749799871274156043 != 1)
(branch (Nat.gcd w 756339464578165537011341373455033500597273317346447848780164906551984484331112752995784358199157578430348127033879599482087940239553781757 != 1)
(branch (Nat.gcd w 4522303288394889734067720792376450615218536818108385809534810016736151673 != 1)
(branch (Nat.gcd w 3079375325271829415343531250023380537 != 1)
(branch (Nat.gcd w 1908530709983028869 != 1)
(branch (Nat.gcd w 1573595606027 != 1)
(branch (Nat.gcd w 1270657 != 1)
pp1270657.down pp1238411.down) pp1212847.down) (branch (Nat.gcd w 1396878241393 != 1)
(branch (Nat.gcd w 1193557 != 1)
pp1193557.down pp1170349.down) pp1155061.down)) (branch (Nat.gcd w 1371254204988644479 != 1)
(branch (Nat.gcd w 1251894799153 != 1)
(branch (Nat.gcd w 1141081 != 1)
pp1141081.down pp1097113.down) pp1095343.down) (branch (Nat.gcd w 1081627341001 != 1)
(branch (Nat.gcd w 1071817 != 1)
pp1071817.down pp1009153.down) pp990151.down))) (branch (Nat.gcd w 574105346980033206999924884180434933 != 1)
(branch (Nat.gcd w 831818023348580699 != 1)
(branch (Nat.gcd w 901640133659 != 1)
(branch (Nat.gcd w 973001 != 1)
pp973001.down pp926659.down) pp922561.down) (branch (Nat.gcd w 799105032619 != 1)
(branch (Nat.gcd w 898423 != 1)
pp898423.down pp889453.down) pp863693.down)) (branch (Nat.gcd w 570247561969958113 != 1)
(branch (Nat.gcd w 715348043833 != 1)
(branch (Nat.gcd w 861001 != 1)
pp861001.down pp830833.down) pp797161.down) (branch (Nat.gcd w 732541 != 1)
pp732541.down pp697381.down)))) (branch (Nat.gcd w 4619715007588896188665978328061738066726852727235580885258680491 != 1)
(branch (Nat.gcd w 74289770296997105731546664241983161 != 1)
(branch (Nat.gcd w 304668890878701281 != 1)
(branch (Nat.gcd w 468968841833 != 1)
(branch (Nat.gcd w 684869 != 1)
pp684869.down pp684757.down) pp649657.down) (branch (Nat.gcd w 406749408239 != 1)
(branch (Nat.gcd w 648629 != 1)
pp648629.down pp627091.down) pp599479.down)) (branch (Nat.gcd w 195167025481835437 != 1)
(branch (Nat.gcd w 337933419127 != 1)
(branch (Nat.gcd w 583367 != 1)
pp583367.down pp579281.down) pp577531.down) (branch (Nat.gcd w 576391 != 1)
pp576391.down pp552793.down))) (branch (Nat.gcd w 23611735341903830732948230875522131 != 1)
(branch (Nat.gcd w 162546581577516041 != 1)
(branch (Nat.gcd w 302968579657 != 1)
(branch (Nat.gcd w 552301 != 1)
pp552301.down pp548557.down) pp536513.down) (branch (Nat.gcd w 278245926631 != 1)
(branch (Nat.gcd w 530713 != 1)
pp530713.down pp524287.down) pp522061.down)) (branch (Nat.gcd w 130291268847780241 != 1)
(branch (Nat.gcd w 264764223847 != 1)
(branch (Nat.gcd w 519499 != 1)
pp519499.down pp509653.down) pp492103.down) (branch (Nat.gcd w 470359 != 1)
pp470359.down pp401201.down))))) (branch (Nat.gcd w 673404209022777421152379730900777236128571562545395467255617023141957076009886653922194931717644125321280098600967885092856201 != 1)
(branch (Nat.gcd w 3872734998630897258688868036910471637753850464504108163440213703969 != 1)
(branch (Nat.gcd w 3109791074372364013678670458869599 != 1)
(branch (Nat.gcd w 60803245030446731 != 1)
(branch (Nat.gcd w 155905356731 != 1)
(branch (Nat.gcd w 398581 != 1)
pp398581.down pp391151.down) pp390001.down) (branch (Nat.gcd w 138947781061 != 1)
(branch (Nat.gcd w 377011 != 1)
pp377011.down pp368551.down) pp368089.down)) (branch (Nat.gcd w 45396713546701579 != 1)
(branch (Nat.gcd w 128686069849 != 1)
(branch (Nat.gcd w 363889 != 1)
pp363889.down pp353641.down) pp352771.down) (branch (Nat.gcd w 93734032649 != 1)
(branch (Nat.gcd w 319411 != 1)
pp319411.down pp293459.down) pp292661.down))) (branch (Nat.gcd w 347925127091044599268800100035821 != 1)
(branch (Nat.gcd w 21691373808390137 != 1)
(branch (Nat.gcd w 82584411641 != 1)
(branch (Nat.gcd w 292561 != 1)
pp292561.down pp282281.down) pp262657.down) (branch (Nat.gcd w 68253563311 != 1)
(branch (Nat.gcd w 262321 != 1)
pp262321.down pp260191.down) pp235003.down)) (branch (Nat.gcd w 11502110063175763 != 1)
(branch (Nat.gcd w 52650633583 != 1)
(branch (Nat.gcd w 232073 != 1)
pp232073.down pp226871.down) pp218461.down) (branch (Nat.gcd w 215143 != 1)
pp215143.down pp201961.down)))) (branch (Nat.gcd w 4750741331743943859142106048903572505469252502489597333753 != 1)
(branch (Nat.gcd w 41314312028881511405998374622687 != 1)
(branch (Nat.gcd w 7182209855727437 != 1)
(branch (Nat.gcd w 37820811137 != 1)
(branch (Nat.gcd w 199081 != 1)
pp199081.down pp189977.down) pp189901.down) (branch (Nat.gcd w 32914930577 != 1)
(branch (Nat.gcd w 184417 != 1)
pp184417.down pp178481.down) pp174763.down)) (branch (Nat.gcd w 4468423404300767 != 1)
(branch (Nat.gcd w 27587799077 != 1)
(branch (Nat.gcd w 169553 != 1)
pp169553.down pp162709.down) pp161971.down) (branch (Nat.gcd w 160967 != 1)
pp160967.down pp159871.down))) (branch (Nat.gcd w 12004812168907345260099769113421 != 1)
(branch (Nat.gcd w 3799509002925847 != 1)
(branch (Nat.gcd w 24585448729 != 1)
(branch (Nat.gcd w 158341 != 1)
pp158341.down pp155269.down) pp154543.down) (branch (Nat.gcd w 22054329061 != 1)
(branch (Nat.gcd w 151201 != 1)
pp151201.down pp145861.down) pp143263.down)) (branch (Nat.gcd w 2489066868851911 != 1)
(branch (Nat.gcd w 18990218041 != 1)
(branch (Nat.gcd w 139921 != 1)
pp139921.down pp135721.down) pp131071.down) (branch (Nat.gcd w 128341 != 1)
pp128341.down pp125539.down)))))) (branch (Nat.gcd w 28627348219172776134992313263244698749536832189247749797534722679320330719517493280560424611379251697706599021633847861538848901468739110163425657039833290100474482189017302470936517384578852251213788899735040488588178411 != 1)
(branch (Nat.gcd w 8273841671088974153058510384426431994111463115942508549575008723807527226053229310231116902916760972354796793383439 != 1)
(branch (Nat.gcd w 4831147843718060518816754982309162693490018724603343445359353 != 1)
(branch (Nat.gcd w 3179848591855478910215053931989 != 1)
(branch (Nat.gcd w 1852694969518433 != 1)
(branch (Nat.gcd w 15212334197 != 1)
(branch (Nat.gcd w 123757 != 1)
pp123757.down pp122921.down) pp121789.down) (branch (Nat.gcd w 14631154319 != 1)
(branch (Nat.gcd w 121369 != 1)
pp121369.down pp120551.down) pp117307.down)) (branch (Nat.gcd w 1432386257257649 != 1)
(branch (Nat.gcd w 12794989301 != 1)
(branch (Nat.gcd w 113233 != 1)
pp113233.down pp112997.down) pp111949.down) (branch (Nat.gcd w 11253524441 != 1)
(branch (Nat.gcd w 111641 != 1)
pp111641.down pp100801.down) pp94253.down))) (branch (Nat.gcd w 482003033350103579858036425081 != 1)
(branch (Nat.gcd w 759071831623493 != 1)
(branch (Nat.gcd w 8553789473 != 1)
(branch (Nat.gcd w 92723 != 1)
pp92723.down pp92251.down) pp88741.down) (branch (Nat.gcd w 7466166733 != 1)
(branch (Nat.gcd w 86461 != 1)
pp86461.down pp86353.down) pp85049.down)) (branch (Nat.gcd w 566284859727079 != 1)
(branch (Nat.gcd w 6961691353 != 1)
(branch (Nat.gcd w 83641 != 1)
pp83641.down pp83233.down) pp81343.down) (branch (Nat.gcd w 80473 != 1)
pp80473.down pp77969.down)))) (branch (Nat.gcd w 187364482089519785557571025322463046753225806005201061 != 1)
(branch (Nat.gcd w 155825079668388015417117131779 != 1)
(branch (Nat.gcd w 445525683950273 != 1)
(branch (Nat.gcd w 5895458363 != 1)
(branch (Nat.gcd w 76913 != 1)
pp76913.down pp76651.down) pp75571.down) (branch (Nat.gcd w 5087871461 != 1)
(branch (Nat.gcd w 71821 != 1)
pp71821.down pp70841.down) pp68743.down)) (branch (Nat.gcd w 286711804282493 != 1)
(branch (Nat.gcd w 4374808189 != 1)
(branch (Nat.gcd w 66739 != 1)
pp66739.down pp65551.down) pp65537.down) (branch (Nat.gcd w 65353 != 1)
pp65353.down pp64171.down))) (branch (Nat.gcd w 51101495311364094119672230187 != 1)
(branch (Nat.gcd w 243542104257761 != 1)
(branch (Nat.gcd w 3948413681 != 1)
(branch (Nat.gcd w 63601 != 1)
pp63601.down pp62081.down) pp61681.down) (branch (Nat.gcd w 3543103327 != 1)
(branch (Nat.gcd w 59581 != 1)
pp59581.down pp59467.down) pp59221.down)) (branch (Nat.gcd w 152677459482571 != 1)
(branch (Nat.gcd w 3121791553 != 1)
(branch (Nat.gcd w 55897 != 1)
pp55897.down pp55849.down) pp48907.down) (branch (Nat.gcd w 48823 != 1)
pp48823.down pp48479.down))))) (branch (Nat.gcd w 263681844122769864312687037474029836139232589077464160106864407082750114227538629367949933766555652989 != 1)
(branch (Nat.gcd w 1170743709104857691611972902280096046191278573137071 != 1)
(branch (Nat.gcd w 8411360873204395599278196431 != 1)
(branch (Nat.gcd w 98518523130631 != 1)
(branch (Nat.gcd w 2173890049 != 1)
(branch (Nat.gcd w 46649 != 1)
pp46649.down pp46601.down) pp45319.down) (branch (Nat.gcd w 1954143211 != 1)
(branch (Nat.gcd w 44371 != 1)
pp44371.down pp44041.down) pp43691.down)) (branch (Nat.gcd w 80085502836593 != 1)
(branch (Nat.gcd w 1903489241 != 1)
(branch (Nat.gcd w 43649 != 1)
pp43649.down pp43609.down) pp42073.down) (branch (Nat.gcd w 41761 != 1)
pp41761.down pp41617.down))) (branch (Nat.gcd w 3694832136900848572333798199 != 1)
(branch (Nat.gcd w 65779355346541 != 1)
(branch (Nat.gcd w 1679887513 != 1)
(branch (Nat.gcd w 41203 != 1)
pp41203.down pp40771.down) pp39157.down) (branch (Nat.gcd w 1483586999 != 1)
(branch (Nat.gcd w 38971 != 1)
pp38971.down pp38069.down) pp37861.down)) (branch (Nat.gcd w 49185675423421 != 1)
(branch (Nat.gcd w 1351663289 != 1)
(branch (Nat.gcd w 36809 != 1)
pp36809.down pp36721.down) pp36389.down) (branch (Nat.gcd w 35911 != 1)
pp35911.down pp34511.down)))) (branch (Nat.gcd w 20433066299604826694739321399331474109113641914369 != 1)
(branch (Nat.gcd w 920602766696872738749689827 != 1)
(branch (Nat.gcd w 32047909091489 != 1)
(branch (Nat.gcd w 1032105539 != 1)
(branch (Nat.gcd w 32611 != 1)
pp32611.down pp31649.down) pp31051.down) (branch (Nat.gcd w 954251381 != 1)
(branch (Nat.gcd w 30941 != 1)
pp30941.down pp30841.down) pp30103.down)) (branch (Nat.gcd w 26569976031959 != 1)
(branch (Nat.gcd w 897300869 != 1)
(branch (Nat.gcd w 29989 != 1)
pp29989.down pp29921.down) pp29611.down) (branch (Nat.gcd w 29077 != 1)
pp29077.down pp28729.down))) (branch (Nat.gcd w 385153747404505767396660253 != 1)
(branch (Nat.gcd w 21423566230093 != 1)
(branch (Nat.gcd w 796622401 != 1)
(branch (Nat.gcd w 28393 != 1)
pp28393.down pp28057.down) pp26893.down) (branch (Nat.gcd w 721459159 != 1)
(branch (Nat.gcd w 26881 != 1)
pp26881.down pp26839.down) pp24919.down)) (branch (Nat.gcd w 15195123689293 != 1)
(branch (Nat.gcd w 618416983 != 1)
(branch (Nat.gcd w 24889 != 1)
pp24889.down pp24847.down) pp24571.down) (branch (Nat.gcd w 24061 != 1)
pp24061.down pp23893.down)))))))) (branch (Nat.gcd w 8717320203972561474777774401863346111051083101148958028782836045161891783310759136042549940256384846182611668713662324609876031032039077343887655172275211545757894382737116472316225576483869523455520721784467196511417305577663328132206081860512895426741519142834507129231480725665443182848069365008205933512511873079860771610314246788097630812258894983709828644342219739509106212173353546278382558162252094044853651272808278136264433447588330448462163179116501007747564264134352610317704187761560603117361691302838733006026963707085195626438740854772160543505989109514739703332142911586134973051669182805369544502357470306228059711535298034302977473595764060883964200350531738496851949 != 1)
(branch (Nat.gcd w 429403108741603714804491924261292792936800106735169007505796917314817832485189218547256172598200260490390582857157512213089304696003648135016948502820448431620909788718933582004751942755074653948668378489273092107059642891278783137051335794507803973923377956956331583826173998945934300396607830847159286302618412509833022100110134409067904238529003562167479892401519803 != 1)
(branch (Nat.gcd w 15852990557158483849913327102814090210889393434669193636041855785430311268741662479902183368787824692022698959974043347557095570901492528493302503272592752683360989384585522963567268301447789 != 1)
(branch (Nat.gcd w 508179616561897837481483076735026957005293499918189631501215440895490999793233502913611663709095907 != 1)
(branch (Nat.gcd w 8524118407398188128427778129277023474547711623068177 != 1)
(branch (Nat.gcd w 133371140851749792526415273 != 1)
(branch (Nat.gcd w 12385182297349 != 1)
(branch (Nat.gcd w 537808081 != 1)
(branch (Nat.gcd w 23311 != 1)
pp23311.down pp23071.down) pp23029.down) (branch (Nat.gcd w 494267471 != 1)
(branch (Nat.gcd w 22651 != 1)
pp22651.down pp21821.down) pp21787.down)) (branch (Nat.gcd w 8734384663289 != 1)
(branch (Nat.gcd w 447206219 != 1)
(branch (Nat.gcd w 21491 != 1)
pp21491.down pp20809.down) pp19531.down) (branch (Nat.gcd w 379118941 != 1)
(branch (Nat.gcd w 19501 != 1)
pp19501.down pp19441.down) pp19301.down))) (branch (Nat.gcd w 38870405278882972877918701 != 1)
(branch (Nat.gcd w 6738717526313 != 1)
(branch (Nat.gcd w 359417437 != 1)
(branch (Nat.gcd w 19121 != 1)
pp19121.down pp18797.down) pp18749.down) (branch (Nat.gcd w 323348843 != 1)
(branch (Nat.gcd w 18041 != 1)
pp18041.down pp17923.down) pp17839.down)) (branch (Nat.gcd w 5355398590667 != 1)
(branch (Nat.gcd w 308650717 != 1)
(branch (Nat.gcd w 17707 != 1)
pp17707.down pp17431.down) pp17351.down) (branch (Nat.gcd w 17293 != 1)
pp17293.down pp16561.down)))) (branch (Nat.gcd w 10220927194142802109514625783292562226569974133 != 1)
(branch (Nat.gcd w 16272869092784490134072053 != 1)
(branch (Nat.gcd w 4296002316533 != 1)
(branch (Nat.gcd w 270171833 != 1)
(branch (Nat.gcd w 16493 != 1)
pp16493.down pp16381.down) pp15901.down) (branch (Nat.gcd w 248534201 != 1)
(branch (Nat.gcd w 15797 != 1)
pp15797.down pp15733.down) pp15241.down)) (branch (Nat.gcd w 3097925449973 != 1)
(branch (Nat.gcd w 215118773 != 1)
(branch (Nat.gcd w 14713 != 1)
pp14713.down pp14621.down) pp14401.down) (branch (Nat.gcd w 14281 != 1)
pp14281.down pp14197.down))) (branch (Nat.gcd w 7282866803399498274659873 != 1)
(branch (Nat.gcd w 2765788127593 != 1)
(branch (Nat.gcd w 197570407 != 1)
(branch (Nat.gcd w 14083 != 1)
pp14083.down pp14029.down) pp13999.down) (branch (Nat.gcd w 194518553 != 1)
(branch (Nat.gcd w 13963 != 1)
pp13963.down pp13931.down) pp13537.down)) (branch (Nat.gcd w 2429695282009 != 1)
(branch (Nat.gcd w 181036829 != 1)
(branch (Nat.gcd w 13469 != 1)
pp13469.down pp13441.down) pp13421.down) (branch (Nat.gcd w 13267 != 1)
pp13267.down pp13001.down))))) (branch (Nat.gcd w 301006244109486051076549918835248848185584407112472393552222086277153406929006962831234274099 != 1)
(branch (Nat.gcd w 3775924347353141596440621323128098452385209607203 != 1)
(branch (Nat.gcd w 2608549859457931845209951 != 1)
(branch (Nat.gcd w 1727359484449 != 1)
(branch (Nat.gcd w 145978153 != 1)
(branch (Nat.gcd w 12227 != 1)
pp12227.down pp11939.down) pp11833.down) (branch (Nat.gcd w 135815921 != 1)
(branch (Nat.gcd w 11807 != 1)
pp11807.down pp11503.down) pp11119.down)) (branch (Nat.gcd w 1293863015563 != 1)
(branch (Nat.gcd w 120325771 != 1)
(branch (Nat.gcd w 11093 != 1)
pp11093.down pp10847.down) pp10753.down) (branch (Nat.gcd w 108585577 != 1)
(branch (Nat.gcd w 10529 != 1)
pp10529.down pp10313.down) pp10303.down))) (branch (Nat.gcd w 1055834053430035723184251 != 1)
(branch (Nat.gcd w 1075495466599 != 1)
(branch (Nat.gcd w 105513143 != 1)
(branch (Nat.gcd w 10301 != 1)
pp10301.down pp10243.down) pp10193.down) (branch (Nat.gcd w 100761443 != 1)
(branch (Nat.gcd w 10039 != 1)
pp10039.down pp10037.down) pp9743.down)) (branch (Nat.gcd w 886459730059 != 1)
(branch (Nat.gcd w 93914581 != 1)
(branch (Nat.gcd w 9721 != 1)
pp9721.down pp9661.down) pp9439.down) (branch (Nat.gcd w 9277 != 1)
pp9277.down pp9181.down)))) (branch (Nat.gcd w 18200170852304851836177325240724027583283283 != 1)
(branch (Nat.gcd w 481666525182730374593177 != 1)
(branch (Nat.gcd w 749235014207 != 1)
(branch (Nat.gcd w 83704057 != 1)
(branch (Nat.gcd w 9161 != 1)
pp9161.down pp9137.down) pp8951.down) (branch (Nat.gcd w 75393193 != 1)
(branch (Nat.gcd w 8719 != 1)
pp8719.down pp8647.down) pp8527.down)) (branch (Nat.gcd w 569447173969 != 1)
(branch (Nat.gcd w 69368641 != 1)
(branch (Nat.gcd w 8389 != 1)
pp8389.down pp8269.down) pp8209.down) (branch (Nat.gcd w 8191 != 1)
pp8191.down pp8101.down))) (branch (Nat.gcd w 235882040111905801468759 != 1)
(branch (Nat.gcd w 504747498833 != 1)
(branch (Nat.gcd w 64160099 != 1)
(branch (Nat.gcd w 8011 != 1)
pp8011.down pp8009.down) pp7867.down) (branch (Nat.gcd w 60699677 != 1)
(branch (Nat.gcd w 7793 != 1)
pp7793.down pp7789.down) pp7699.down)) (branch (Nat.gcd w 413888788981 != 1)
(branch (Nat.gcd w 56534461 != 1)
(branch (Nat.gcd w 7549 != 1)
pp7549.down pp7489.down) pp7321.down) (branch (Nat.gcd w 7207 != 1)
pp7207.down pp7027.down)))))) (branch (Nat.gcd w 6528296314799324928171683874403002342740510176216795634743089266269617043925599825012389394539535065449592126098589261726765777920991058960887240070057535091522356821 != 1)
(branch (Nat.gcd w 169584656888130439819890475931811002254259450762808010791688327127236322840912666977453 != 1)
(branch (Nat.gcd w 2829615193670129379730206846543501037447428263 != 1)
(branch (Nat.gcd w 67948522089221466199979 != 1)
(branch (Nat.gcd w 288965372221 != 1)
(branch (Nat.gcd w 44586541 != 1)
(branch (Nat.gcd w 6829 != 1)
pp6829.down pp6529.down) pp6481.down) (branch (Nat.gcd w 38278393 != 1)
(branch (Nat.gcd w 6211 != 1)
pp6211.down pp6163.down) pp6143.down)) (branch (Nat.gcd w 222282133867 != 1)
(branch (Nat.gcd w 36868823 != 1)
(branch (Nat.gcd w 6091 != 1)
pp6091.down pp6053.down) pp6029.down) (branch (Nat.gcd w 33568411 != 1)
(branch (Nat.gcd w 5839 != 1)
pp5839.down pp5749.down) pp5581.down))) (branch (Nat.gcd w 20014037902159559764889 != 1)
(branch (Nat.gcd w 148338746837 != 1)
(branch (Nat.gcd w 28357627 != 1)
(branch (Nat.gcd w 5419 != 1)
pp5419.down pp5233.down) pp5231.down) (branch (Nat.gcd w 26418871 != 1)
(branch (Nat.gcd w 5167 != 1)
pp5167.down pp5113.down) pp5107.down)) (branch (Nat.gcd w 125489042971 != 1)
(branch (Nat.gcd w 25438687 != 1)
(branch (Nat.gcd w 5101 != 1)
pp5101.down pp4987.down) pp4933.down) (branch (Nat.gcd w 4909 != 1)
pp4909.down pp4861.down)))) (branch (Nat.gcd w 13216261636329743086756296154724679524311 != 1)
(branch (Nat.gcd w 9482965287027570938191 != 1)
(branch (Nat.gcd w 101065249361 != 1)
(branch (Nat.gcd w 21956387 != 1)
(branch (Nat.gcd w 4733 != 1)
pp4733.down pp4639.down) pp4603.down) (branch (Nat.gcd w 20939551 != 1)
(branch (Nat.gcd w 4591 != 1)
pp4591.down pp4561.down) pp4481.down)) (branch (Nat.gcd w 79926268223 != 1)
(branch (Nat.gcd w 18890633 != 1)
(branch (Nat.gcd w 4423 != 1)
pp4423.down pp4271.down) pp4231.down) (branch (Nat.gcd w 4219 != 1)
pp4219.down pp4133.down))) (branch (Nat.gcd w 4136549792581664366659 != 1)
(branch (Nat.gcd w 67430673389 != 1)
(branch (Nat.gcd w 16653661 != 1)
(branch (Nat.gcd w 4111 != 1)
pp4111.down pp4051.down) pp4049.down) (branch (Nat.gcd w 15806551 != 1)
(branch (Nat.gcd w 4021 != 1)
pp4021.down pp3931.down) pp3881.down)) (branch (Nat.gcd w 54216723259 != 1)
(branch (Nat.gcd w 14760883 != 1)
(branch (Nat.gcd w 3851 != 1)
pp3851.down pp3833.down) pp3673.down) (branch (Nat.gcd w 3637 != 1)
pp3637.down pp3571.down))))) (branch (Nat.gcd w 48757816039330003738890126852089045026437732263489004722532520797459381902713 != 1)
(branch (Nat.gcd w 534675003420610094290299987936066202753 != 1)
(branch (Nat.gcd w 1635641365582646624491 != 1)
(branch (Nat.gcd w 42391403731 != 1)
(branch (Nat.gcd w 12262483 != 1)
(branch (Nat.gcd w 3541 != 1)
pp3541.down pp3463.down) pp3457.down) (branch (Nat.gcd w 11688661 != 1)
(branch (Nat.gcd w 3449 != 1)
pp3449.down pp3389.down) pp3301.down)) (branch (Nat.gcd w 33388238579 != 1)
(branch (Nat.gcd w 10535891 != 1)
(branch (Nat.gcd w 3271 != 1)
pp3271.down pp3221.down) pp3169.down) (branch (Nat.gcd w 3137 != 1)
pp3137.down pp3121.down))) (branch (Nat.gcd w 626345746198154592499 != 1)
(branch (Nat.gcd w 28043418077 != 1)
(branch (Nat.gcd w 9350923 != 1)
(branch (Nat.gcd w 3079 != 1)
pp3079.down pp3037.down) pp2999.down) (branch (Nat.gcd w 8002457 != 1)
(branch (Nat.gcd w 2857 != 1)
pp2857.down pp2801.down) pp2791.down)) (branch (Nat.gcd w 20938470491 != 1)
(branch (Nat.gcd w 7666961 != 1)
(branch (Nat.gcd w 2789 != 1)
pp2789.down pp2749.down) pp2731.down) (branch (Nat.gcd w 2657 != 1)
pp2657.down pp2617.down)))) (branch (Nat.gcd w 14809948094388866580365502271887859679 != 1)
(branch (Nat.gcd w 230831074100330753297 != 1)
(branch (Nat.gcd w 16366894183 != 1)
(branch (Nat.gcd w 6492223 != 1)
(branch (Nat.gcd w 2557 != 1)
pp2557.down pp2539.down) pp2521.down) (branch (Nat.gcd w 5903531 != 1)
(branch (Nat.gcd w 2467 != 1)
pp2467.down pp2393.down) pp2389.down)) (branch (Nat.gcd w 12561724753 != 1)
(branch (Nat.gcd w 5507113 != 1)
(branch (Nat.gcd w 2383 != 1)
pp2383.down pp2311.down) pp2281.down) (branch (Nat.gcd w 2269 != 1)
pp2269.down pp2251.down))) (branch (Nat.gcd w 112440293796856922167 != 1)
(branch (Nat.gcd w 11124196103 != 1)
(branch (Nat.gcd w 5008643 != 1)
(branch (Nat.gcd w 2239 != 1)
pp2239.down pp2237.down) pp2221.down) (branch (Nat.gcd w 4721029 != 1)
(branch (Nat.gcd w 2203 != 1)
pp2203.down pp2143.down) pp2141.down)) (branch (Nat.gcd w 9194480731 != 1)
(branch (Nat.gcd w 4414057 != 1)
(branch (Nat.gcd w 2113 != 1)
pp2113.down pp2089.down) pp2083.down) (branch (Nat.gcd w 2053 != 1)
pp2053.down pp2029.down))))))) (branch (Nat.gcd w 60007892160217799520855062968054802383049950550775882425753214993288483611853321404740450982574861366603630684067091383480695496064098281775349546428993448991081973822605221296213709280540600112542027695563804663918038688023098785177377607940134094442864609216402990527 != 1)
(branch (Nat.gcd w 26091331421040424314229958636875715795307223231392230291843217011664317539970886591114990601575581918291186187907558635324878549925635703978527 != 1)
(branch (Nat.gcd w 370639432246041443902542484876391853210985892419488085836718745890968831631 != 1)
(branch (Nat.gcd w 1626359433551569170673027934118274066031 != 1)
(branch (Nat.gcd w 51753430122942857003 != 1)
(branch (Nat.gcd w 7801338481 != 1)
(branch (Nat.gcd w 4040051 != 1)
(branch (Nat.gcd w 2017 != 1)
pp2017.down pp2003.down) pp1931.down) (branch (Nat.gcd w 3545653 != 1)
(branch (Nat.gcd w 1889 != 1)
pp1889.down pp1877.down) pp1871.down)) (branch (Nat.gcd w 5976011563 != 1)
(branch (Nat.gcd w 3351661 != 1)
(branch (Nat.gcd w 1861 != 1)
pp1861.down pp1801.down) pp1783.down) (branch (Nat.gcd w 3051973 != 1)
(branch (Nat.gcd w 1753 != 1)
pp1753.down pp1741.down) pp1723.down))) (branch (Nat.gcd w 21186802316649745469 != 1)
(branch (Nat.gcd w 4800723283 != 1)
(branch (Nat.gcd w 2876407 != 1)
(branch (Nat.gcd w 1699 != 1)
pp1699.down pp1693.down) pp1669.down) (branch (Nat.gcd w 2712509 != 1)
(branch (Nat.gcd w 1657 != 1)
pp1657.down pp1637.down) pp1627.down)) (branch (Nat.gcd w 4207008857 != 1)
(branch (Nat.gcd w 2614673 != 1)
(branch (Nat.gcd w 1621 != 1)
pp1621.down pp1613.down) pp1609.down) (branch (Nat.gcd w 1601 != 1)
pp1601.down pp1597.down)))) (branch (Nat.gcd w 23645295383409699945711850089455537 != 1)
(branch (Nat.gcd w 7840067526137509381 != 1)
(branch (Nat.gcd w 3050087609 != 1)
(branch (Nat.gcd w 2134421 != 1)
(branch (Nat.gcd w 1471 != 1)
pp1471.down pp1451.down) pp1429.down) (branch (Nat.gcd w 1945829 != 1)
(branch (Nat.gcd w 1409 != 1)
pp1409.down pp1381.down) pp1321.down)) (branch (Nat.gcd w 2039970467 != 1)
(branch (Nat.gcd w 1633283 != 1)
(branch (Nat.gcd w 1279 != 1)
pp1279.down pp1277.down) pp1249.down) (branch (Nat.gcd w 1231 != 1)
pp1231.down pp1201.down))) (branch (Nat.gcd w 2214138296980636979 != 1)
(branch (Nat.gcd w 1591776601 != 1)
(branch (Nat.gcd w 1382951 != 1)
(branch (Nat.gcd w 1181 != 1)
pp1181.down pp1171.down) pp1151.down) (branch (Nat.gcd w 1261093 != 1)
(branch (Nat.gcd w 1129 != 1)
pp1129.down pp1117.down) pp1103.down)) (branch (Nat.gcd w 1262940733 != 1)
(branch (Nat.gcd w 1188091 != 1)
(branch (Nat.gcd w 1093 != 1)
pp1093.down pp1087.down) pp1063.down) (branch (Nat.gcd w 1051 != 1)
pp1051.down pp1013.down))))) (branch (Nat.gcd w 31811384062520161955582640990891209481134860686321279480509537723 != 1)
(branch (Nat.gcd w 380966623471366145362327751465327 != 1)
(branch (Nat.gcd w 774358108539233213 != 1)
(branch (Nat.gcd w 982920377 != 1)
(branch (Nat.gcd w 999919 != 1)
(branch (Nat.gcd w 1009 != 1)
pp1009.down pp991.down) pp983.down) (branch (Nat.gcd w 864779 != 1)
(branch (Nat.gcd w 941 != 1)
pp941.down pp919.down) pp911.down)) (branch (Nat.gcd w 668299433 != 1)
(branch (Nat.gcd w 774391 != 1)
(branch (Nat.gcd w 883 != 1)
pp883.down pp877.down) pp863.down) (branch (Nat.gcd w 859 != 1)
pp859.down pp857.down))) (branch (Nat.gcd w 309837895305963223 != 1)
(branch (Nat.gcd w 575204137 != 1)
(branch (Nat.gcd w 695531 != 1)
(branch (Nat.gcd w 839 != 1)
pp839.down pp829.down) pp827.down) (branch (Nat.gcd w 665831 != 1)
(branch (Nat.gcd w 821 != 1)
pp821.down pp811.down) pp809.down)) (branch (Nat.gcd w 467821919 != 1)
(branch (Nat.gcd w 608351 != 1)
(branch (Nat.gcd w 787 != 1)
pp787.down pp773.down) pp769.down) (branch (Nat.gcd w 761 != 1)
pp761.down pp757.down)))) (branch (Nat.gcd w 24941268257381899515551744894743 != 1)
(branch (Nat.gcd w 157993952923840183 != 1)
(branch (Nat.gcd w 412356827 != 1)
(branch (Nat.gcd w 557993 != 1)
(branch (Nat.gcd w 751 != 1)
pp751.down pp743.down) pp739.down) (branch (Nat.gcd w 532891 != 1)
(branch (Nat.gcd w 733 != 1)
pp733.down pp727.down) pp719.down)) (branch (Nat.gcd w 343433219 != 1)
(branch (Nat.gcd w 497009 != 1)
(branch (Nat.gcd w 709 != 1)
pp709.down pp701.down) pp691.down) (branch (Nat.gcd w 683 != 1)
pp683.down pp673.down))) (branch (Nat.gcd w 54704964739267247 != 1)
(branch (Nat.gcd w 257345147 != 1)
(branch (Nat.gcd w 417091 != 1)
(branch (Nat.gcd w 661 != 1)
pp661.down pp631.down) pp617.down) (branch (Nat.gcd w 368413 != 1)
(branch (Nat.gcd w 613 != 1)
pp613.down pp601.down) pp577.down)) (branch (Nat.gcd w 179060461 != 1)
(branch (Nat.gcd w 321473 != 1)
(branch (Nat.gcd w 571 != 1)
pp571.down pp563.down) pp557.down) (branch (Nat.gcd w 547 != 1)
pp547.down pp541.down)))))) (branch (Nat.gcd w 902201153261617003774955235445632285874908690298657660553291050194059203611189678199560116490263709943061971358707 != 1)
(branch (Nat.gcd w 4797487275123575797193748000715708603735390954817773104656611 != 1)
(branch (Nat.gcd w 151624023446353085867530642080091 != 1)
(branch (Nat.gcd w 17092564102090369 != 1)
(branch (Nat.gcd w 138693847 != 1)
(branch (Nat.gcd w 272483 != 1)
(branch (Nat.gcd w 523 != 1)
pp523.down pp521.down) pp509.down) (branch (Nat.gcd w 250997 != 1)
(branch (Nat.gcd w 503 != 1)
pp503.down pp499.down) pp491.down)) (branch (Nat.gcd w 103935053 != 1)
(branch (Nat.gcd w 227429 != 1)
(branch (Nat.gcd w 487 != 1)
pp487.down pp467.down) pp457.down) (branch (Nat.gcd w 197111 != 1)
(branch (Nat.gcd w 449 != 1)
pp449.down pp439.down) pp433.down))) (branch (Nat.gcd w 4950300653585237 != 1)
(branch (Nat.gcd w 76027969 != 1)
(branch (Nat.gcd w 181451 != 1)
(branch (Nat.gcd w 431 != 1)
pp431.down pp421.down) pp419.down) (branch (Nat.gcd w 164009 != 1)
(branch (Nat.gcd w 409 != 1)
pp409.down pp401.down) pp397.down)) (branch (Nat.gcd w 51881689 != 1)
(branch (Nat.gcd w 141367 != 1)
(branch (Nat.gcd w 379 != 1)
pp379.down pp373.down) pp367.down) (branch (Nat.gcd w 353 != 1)
pp353.down pp349.down)))) (branch (Nat.gcd w 1696892594274985369103718871 != 1)
(branch (Nat.gcd w 1056720807196099 != 1)
(branch (Nat.gcd w 35360399 != 1)
(branch (Nat.gcd w 111547 != 1)
(branch (Nat.gcd w 337 != 1)
pp337.down pp331.down) pp317.down) (branch (Nat.gcd w 97343 != 1)
(branch (Nat.gcd w 313 != 1)
pp313.down pp311.down) pp307.down)) (branch (Nat.gcd w 22027871 != 1)
(branch (Nat.gcd w 79523 != 1)
(branch (Nat.gcd w 283 != 1)
pp283.down pp281.down) pp277.down) (branch (Nat.gcd w 271 != 1)
pp271.down pp269.down))) (branch (Nat.gcd w 227684495568347 != 1)
(branch (Nat.gcd w 16965341 != 1)
(branch (Nat.gcd w 67591 != 1)
(branch (Nat.gcd w 263 != 1)
pp263.down pp257.down) pp251.down) (branch (Nat.gcd w 57599 != 1)
(branch (Nat.gcd w 241 != 1)
pp241.down pp239.down) pp233.down)) (branch (Nat.gcd w 11592209 != 1)
(branch (Nat.gcd w 51983 != 1)
(branch (Nat.gcd w 229 != 1)
pp229.down pp227.down) pp223.down) (branch (Nat.gcd w 211 != 1)
pp211.down pp199.down))))) (branch (Nat.gcd w 146764492647036626206590616592743807189786146361 != 1)
(branch (Nat.gcd w 3913826370181318129301491 != 1)
(branch (Nat.gcd w 40703767729297 != 1)
(branch (Nat.gcd w 7262011 != 1)
(branch (Nat.gcd w 38021 != 1)
(branch (Nat.gcd w 197 != 1)
pp197.down pp193.down) pp191.down) (branch (Nat.gcd w 32399 != 1)
(branch (Nat.gcd w 181 != 1)
pp181.down pp179.down) pp173.down)) (branch (Nat.gcd w 4273697 != 1)
(branch (Nat.gcd w 27221 != 1)
(branch (Nat.gcd w 167 != 1)
pp167.down pp163.down) pp157.down) (branch (Nat.gcd w 151 != 1)
pp151.down pp149.down))) (branch (Nat.gcd w 3902252121947 != 1)
(branch (Nat.gcd w 2494633 != 1)
(branch (Nat.gcd w 19043 != 1)
(branch (Nat.gcd w 139 != 1)
pp139.down pp137.down) pp131.down) (branch (Nat.gcd w 14351 != 1)
(branch (Nat.gcd w 127 != 1)
pp127.down pp113.down) pp109.down)) (branch (Nat.gcd w 1113121 != 1)
(branch (Nat.gcd w 11021 != 1)
(branch (Nat.gcd w 107 != 1)
pp107.down pp103.down) pp101.down) (branch (Nat.gcd w 97 != 1)
pp97.down pp89.down)))) (branch (Nat.gcd w 35988942183055991959 != 1)
(branch (Nat.gcd w 138896412997 != 1)
(branch (Nat.gcd w 478661 != 1)
(branch (Nat.gcd w 6557 != 1)
(branch (Nat.gcd w 83 != 1)
pp83.down pp79.down) pp73.down) (branch (Nat.gcd w 4757 != 1)
(branch (Nat.gcd w 71 != 1)
pp71.down pp67.down) pp61.down)) (branch (Nat.gcd w 146969 != 1)
(branch (Nat.gcd w 3127 != 1)
(branch (Nat.gcd w 59 != 1)
pp59.down pp53.down) pp47.down) (branch (Nat.gcd w 43 != 1)
pp43.down pp41.down))) (branch (Nat.gcd w 247110827 != 1)
(branch (Nat.gcd w 33263 != 1)
(branch (Nat.gcd w 1147 != 1)
(branch (Nat.gcd w 37 != 1)
pp37.down pp31.down) pp29.down) (branch (Nat.gcd w 437 != 1)
(branch (Nat.gcd w 23 != 1)
pp23.down pp19.down) pp17.down)) (branch (Nat.gcd w 1001 != 1)
(branch (Nat.gcd w 143 != 1)
(branch (Nat.gcd w 13 != 1)
pp13.down pp11.down) pp7.down) (branch (Nat.gcd w 5 != 1)
pp5.down pp3.down)))))))))
end Chain5
namespace Chain5
open ArithmeticFunction
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem evenCases : ∀ i : Fin 65, row pick i.val = true := by
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem oddCases : odds pick = true := by decide +kernel

theorem no_five : ∀ k : ℕ, 0<k → k ≤ 2^64 → sigma 1 (sigma 1 k) ≠ 5*k :=
  join pick pick_prime evenCases oddCases

end Chain5

theorem OMA.solution : OMA.R_Superperfect_twoFivePerfect_R3.H1 := Chain5.no_five
