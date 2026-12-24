/-
Vincent M. Stark, 20 December 2026. Developed with OpenAI Codex (GPT-6).
Source https://mathoverflow.net/questions/485037
Preprint https://github.com/vincentmstark-spec/lucas-product-powers/releases/tag/v1.0.0
Full formal proof https://github.com/vincentmstark-spec/lucas-product-powers/releases/tag/v1.1.0
The prime-divisor estimate uses the OpenAI spectral inequality, distributed in
Siddhartha Mahajan's Surányi project. See the preprint for credits, including
Bugeaud, Luca, Mignotte and Siksek for the Fibonacci classification and
McDaniel and Ribenboim for the square cases.
-/
import OMAStatements.S_mo_485037

namespace OMA.R_mo_485037_R2

open OMA.S_mo_485037
open Nat (fib)

/-! ## 6. Fibonacci and Lucas identities -/

section
/- Elementary identities used in both square classifications. -/
namespace Sun
open Nat (fib)

lemma Lpos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [lucas]; omega

lemma Lgt (n : ℕ) (hn : 2 ≤ n) : 3 ≤ lucas n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, lucas]
  cases m with
  | zero => decide
  | succ m => rw [show m.succ+1=m+2 by rfl, lucas]; have := Lpos m; have := Lpos (m+1); omega

lemma Lformula (n : ℕ) : lucas n + fib n = 2 * fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 =>
    rw [lucas, Nat.fib_add_two (n := n+1), Nat.fib_add_two (n := n)]
    rw [Nat.fib_add_two] at h1
    omega

lemma fib_twice (n : ℕ) : fib (2*n) = fib n * lucas n := by
  rw [Nat.fib_two_mul, ← Lformula n, Nat.add_sub_cancel]

lemma fib_add_cast {R : Type*} [CommRing R] (m n : ℕ) :
    (fib (m+n) : R) = fib m * (fib (n+1) : R) +
      ((fib (m+1) : R) - fib m) * fib n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← Nat.add_assoc, Nat.fib_add, Nat.fib_add_two]
    push_cast
    ring

lemma Lcast {R : Type*} [CommRing R] (n : ℕ) :
    (lucas n : R) = 2 * fib (n+1) - (fib n : R) := by
  apply eq_sub_of_add_eq
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun t : ℕ => (t : R)) (Lformula n)

lemma cassini {R : Type*} [CommRing R] (n : ℕ) :
    (fib (n+1) : R)^2 - fib (n+1) * (fib n : R) - (fib n : R)^2 = (-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

lemma Ldouble {R : Type*} [CommRing R] (n : ℕ) :
    (lucas (2*n) : R) + 2 * (-1)^n = (lucas n : R)^2 := by
  rw [Lcast, Lcast, fib_twice, two_mul n, Nat.fib_add, Nat.cast_mul, Lcast]
  push_cast
  linear_combination -2 * cassini (R := R) n

lemma Lproduct {R : Type*} [CommRing R] (m n : ℕ) :
    (lucas (m+2*n) : R) + (-1)^n * (lucas m : R) = (lucas (m+n) : R) * (lucas n : R) := by
  rw [Lcast, Lcast, Lcast, Lcast, Nat.fib_add, Nat.fib_add, fib_add_cast m (2*n),
      fib_add_cast m n, fib_twice, two_mul n, Nat.fib_add, Nat.cast_mul, Lcast]
  push_cast
  simp only [Lcast]
  linear_combination ((fib m : R) - 2 * fib (m+1)) * cassini (R := R) n

lemma Ltriple {R : Type*} [CommRing R] (n : ℕ) :
    (lucas (3*n) : R) = (lucas n : R) * ((lucas n : R)^2 - 3 * (-1)^n) := by
  have h := Lproduct (R := R) n n
  rw [show n+2*n=3*n by omega, ← two_mul n] at h
  linear_combination h + (lucas n : R) * Ldouble (R := R) n

lemma FgcdL (n : ℕ) : Nat.gcd (fib n) (lucas n) ∣ 2 := by
  let g := Nat.gcd (fib n) (lucas n)
  have hg : g ∣ fib n := Nat.gcd_dvd_left _ _
  have hl : g ∣ lucas n := Nat.gcd_dvd_right _ _
  have hc : Nat.Coprime g (fib (n+1)) := (Nat.fib_coprime_fib_succ n).of_dvd_left hg
  have h : g ∣ 2 * fib (n+1) := by rw [← Lformula]; exact dvd_add hl hg
  exact hc.dvd_of_dvd_mul_right h

lemma Lperiod (k d : ℕ) (h0 : lucas d % k = lucas 0 % k)
    (h1 : lucas (d+1) % k = lucas 1 % k) (n : ℕ) :
    lucas (d+n) % k = lucas n % k := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ha hb =>
    rw [← Nat.add_assoc]
    change (lucas (d+n+1) + lucas (d+n)) % k = (lucas (n+1) + lucas n) % k
    rw [Nat.add_mod, Nat.add_mod (lucas (n+1)) (lucas n)]
    rw [← Nat.add_assoc] at hb
    rw [ha, hb]

lemma Lperiodic (k d : ℕ) (hd : 0 < d) (h0 : lucas d % k = lucas 0 % k)
    (h1 : lucas (d+1) % k = lucas 1 % k) (n : ℕ) : lucas n % k = lucas (n%d) % k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < d
    · rw [Nat.mod_eq_of_lt h]
    · have e := Lperiod k d h0 h1 (n-d)
      rw [Nat.add_sub_of_le (by omega : d ≤ n)] at e
      rw [e, ih (n-d) (by omega), show (n-d)%d = n%d by
        have hh := Nat.add_mod_right (n-d) d
        rw [Nat.sub_add_cancel (by omega : d ≤ n)] at hh
        exact hh.symm]

lemma Lmod8 (n : ℕ) : lucas n % 8 = lucas (n%12) % 8 := Lperiodic 8 12 (by decide) (by decide) (by decide) n

lemma Lmod16 (n : ℕ) : lucas n % 16 = lucas (n%24) % 16 :=
  Lperiodic 16 24 (by decide) (by decide) (by decide) n

lemma Lmod3 (n : ℕ) : lucas n % 3 = lucas (n%8) % 3 :=
  Lperiodic 3 8 (by decide) (by decide) (by decide) n

end Sun

end

/-! ## 7. Negation periods modulo primes congruent to 3 modulo 4 -/

section
/- Negation periods modulo primes that are 3 modulo 4. -/
namespace Sun
open Nat (fib)

variable {p m n d k : ℕ} {a b : ZMod p}

lemma Scale.shift (h : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = a)) (m : ℕ) :
    (fib (n+m) : ZMod p) = a * fib m ∧ (fib (n+m+1) : ZMod p) = a * fib (m+1) := by
  rw [fib_add_cast n m, Nat.fib_add]
  push_cast
  simp [h.1,h.2]

lemma Scale.shiftL (h : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = a)) (m : ℕ) :
    (lucas (n+m) : ZMod p) = a * lucas m := by
  rw [Lcast,Lcast, (Scale.shift h m).1,(Scale.shift h m).2]
  ring

lemma Scale.add (h : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = a)) (h' : ((fib m : ZMod p) = 0 ∧ (fib (m+1) : ZMod p) = b)) :
    ((fib (n+m) : ZMod p) = 0 ∧ (fib ((n+m)+1) : ZMod p) = (a*b)) := by
  rw [(Scale.shift h m).1,(Scale.shift h m).2,h'.1,h'.2,mul_zero]
  exact ⟨rfl,rfl⟩

lemma Scale.mul (h : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = a)) (k : ℕ) :
    ((fib (n*k) : ZMod p) = 0 ∧ (fib ((n*k)+1) : ZMod p) = (a^k)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,pow_succ]; exact Scale.add ih h

lemma Scale.back (h : ((fib (n+d) : ZMod p) = 0 ∧ (fib ((n+d)+1) : ZMod p) = a)) :
    (fib n : ZMod p) = -a * (-1)^d * fib d ∧
    (lucas n : ZMod p) = a * (-1)^d * lucas d := by
  have h1 := h.1
  have h2 := h.2
  rw [fib_add_cast] at h1
  rw [Nat.fib_add] at h2
  push_cast at h2
  have h3 := cassini (R := ZMod p) d
  have he : ((-1 : ZMod p)^d)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
  have hu : (fib n : ZMod p)*(-1)^d = -a * fib d := by
    linear_combination (fib (d+1) : ZMod p) * h1 - (fib d : ZMod p) * h2 -
      (fib n : ZMod p) * h3
  have hv : (fib (n+1) : ZMod p)*(-1)^d = a * (fib (d+1) - (fib d : ZMod p)) := by
    linear_combination -(fib d : ZMod p) * h1 +
      ((fib (d+1) : ZMod p) - fib d) * h2 - (fib (n+1) : ZMod p) * h3
  constructor
  · linear_combination (-1 : ZMod p)^d * hu - (fib n : ZMod p) * he
  · rw [Lcast,Lcast]
    linear_combination 2 * (-1 : ZMod p)^d * hv - (-1 : ZMod p)^d * hu -
      (2*(fib (n+1) : ZMod p) - fib n) * he

lemma scale_of_L (h : (lucas d : ZMod p) = 0) :
    ((fib (2*d) : ZMod p) = 0 ∧ (fib ((2*d)+1) : ZMod p) = (-((-1)^d))) := by
  constructor
  · rw [fib_twice, Nat.cast_mul, h, mul_zero]
  · rw [Nat.fib_two_mul_add_one]
    push_cast
    rw [Lcast] at h
    linear_combination (fib (d+1) : ZMod p) * h - cassini (R := ZMod p) d

lemma scale_of_F (h : (fib d : ZMod p) = 0) :
    ((fib (2*d) : ZMod p) = 0 ∧ (fib ((2*d)+1) : ZMod p) = ((-1)^d)) := by
  constructor
  · rw [fib_twice, Nat.cast_mul, h, zero_mul]
  · have h' := cassini (R := ZMod p) d
    rw [Nat.fib_two_mul_add_one]
    push_cast
    simpa [h] using h'

lemma prime_three_mod_four (n : ℕ) (hn : n%4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h : p%4 = 3
    · exact ⟨p,hp,h,dvd_mul_right _ _⟩
    have hk : 0 < k := by by_contra! h0; simp [show k=0 by omega] at hn
    have hlt : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
    have ht : k%4=3 := by
      rw [Nat.mul_mod] at hn
      have : p%4=0 ∨ p%4=1 ∨ p%4=2 := by omega
      rcases this with q|q|q <;> rw [q] at hn <;> omega
    obtain ⟨r,hr,h3,hd⟩ := ih k hlt ht
    exact ⟨r,hr,h3,dvd_trans hd (dvd_mul_left _ _)⟩

lemma Lpow_mod (k : ℕ) : lucas (2^(k+1)) % 4 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : Even (2^(k+1)) := by rw [pow_succ]; rw [mul_comm]; exact even_two_mul _
    have ha := Ldouble (R := ZMod 4) (2^(k+1))
    have hb : (lucas (2^(k+1)) : ZMod 4) = 3 := by
      exact (ZMod.natCast_eq_natCast_iff' _ 3 _).mpr ih
    rw [hb,he.neg_one_pow] at ha
    rw [show 2^(k.succ+1)=2*2^(k+1) by rw [pow_succ _ k.succ, mul_comm]]
    apply (ZMod.natCast_eq_natCast_iff' _ 3 _).mp
    have hb' : (3:ZMod 4)^2 = (↑(3 : ℕ) : ZMod 4) + 2*1 := by decide
    exact add_right_cancel (ha.trans hb')

lemma has_neg_scale (n : ℕ) (hn : 0 < n) (h4 : n%4=0) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = (-1)) := by
  obtain ⟨k,t,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hk : 2 ≤ k := by
    have ht := Nat.odd_iff.mp ho
    by_contra! h
    interval_cases k <;> norm_num at he <;> omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  obtain ⟨p,hp,h3,hpd⟩ := prime_three_mod_four _ (Lpow_mod j)
  have hL := scale_of_L ((ZMod.natCast_eq_zero_iff _ _).mpr hpd)
  have hE : Even (2^(j+1)) := by rw [pow_succ]; rw [mul_comm]; exact even_two_mul _
  have hT := Scale.mul hL t
  rw [hE.neg_one_pow, ho.neg_one_pow] at hT
  rw [he, pow_succ _ (j+1), mul_comm (2^(j+1)) 2]
  exact ⟨p,hp,h3,hT⟩

lemma negScale_ne (hp : p%4 = 3) (h : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = (-1))) (h' : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = 1)) : False := by
  have he : (-1 : ZMod p) = 1 := h.2.symm.trans h'.2
  have hd : p ∣ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_ofNat, show (2:ZMod p) = 1 + 1 by ring]
    exact neg_eq_iff_add_eq_zero.mp he
  have := Nat.le_of_dvd (by decide) hd
  omega

end Sun

end

/-! ## 8. Congruence obstructions for odd multipliers -/

section
/- If an odd multiplier is not one, one of n±d gives a negative
   identity matrix unless the Lucas indices are both odd and
   in opposite classes modulo 4. -/
namespace Sun
open Nat (fib)

lemma F_block {p d r : ℕ} (hp : p%4=3) (h : ((fib (d*(2*r)) : ZMod p) = 0 ∧ (fib ((d*(2*r))+1) : ZMod p) = (-1)))
    (he : Even (d*r)) : (fib d : ZMod p) ≠ 0 := by
  intro e
  have ht := Scale.mul (scale_of_F e) r
  rw [← pow_mul, he.neg_one_pow, show 2*d*r=d*(2*r) by ring] at ht
  exact negScale_ne hp h ht

lemma L_block {p d r : ℕ} (hp : p%4=3) (h : ((fib (d*(4*r)) : ZMod p) = 0 ∧ (fib ((d*(4*r))+1) : ZMod p) = (-1))) :
    (lucas d : ZMod p) ≠ 0 := by
  intro e
  have ht := Scale.mul (scale_of_L e) (2*r)
  rw [pow_mul, neg_sq, ← pow_mul (-1 : ZMod p) d 2, Nat.mul_comm d 2, pow_mul (-1 : ZMod p) 2 d] at ht
  norm_num at ht
  rw [show 2*d*(2*r)=d*(4*r) by ring] at ht
  exact negScale_ne hp h ht

lemma Fodd_exclude {n d r x : ℕ} (h : d < n) (he : n = d*(2*r+1))
    (hx : fib n * fib d = x^2) : False := by
  by_cases hv : Even (d*r)
  · have hi : n = d*(2*r)+d := by rw [he]; ring
    have h4 : d*(2*r)%4=0 := by
      rw [show d*(2*r)=2*(d*r) by ring]
      rw [Nat.even_iff] at hv
      omega
    obtain ⟨p,hp,h3,hn⟩ := has_neg_scale (d*(2*r)) (by omega) h4
    let _ : Fact p.Prime := ⟨hp⟩
    have hnz := F_block (d := d) h3 hn hv
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (x : ZMod p)) hnz _ h3
    rw [← Nat.cast_pow, ← hx, Nat.cast_mul, hi, (Scale.shift hn d).1]
    ring
  · have ho : Odd d := by
      rcases Nat.even_or_odd d with h|h
      · exact False.elim (hv (h.mul_right _))
      · exact h
    have hu : Even (d*(r+1)) := by
      rw [Nat.even_iff, Nat.mul_add, Nat.mul_one]
      rw [Nat.even_iff] at hv
      rw [Nat.odd_iff] at ho
      omega
    have hi : n+d = d*(2*(r+1)) := by rw [he]; ring
    have h4 : (n+d)%4=0 := by
      rw [hi, show d*(2*(r+1))=2*(d*(r+1)) by ring]
      rw [Nat.even_iff] at hu
      omega
    obtain ⟨p,hp,h3,hn⟩ := has_neg_scale (n+d) (by omega) h4
    let _ : Fact p.Prime := ⟨hp⟩
    have hnz := F_block (d := d) h3 (hi ▸ hn) hu
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (x : ZMod p)) hnz _ h3
    rw [← Nat.cast_pow, ← hx, Nat.cast_mul, (Scale.back hn).1, ho.neg_one_pow]
    ring

lemma Lodd_exclude {n d r x : ℕ} (h : d < n) (he : n = d*(2*r+1))
    (hx : lucas n * lucas d = x^2) : Odd d ∧ Odd r := by
  rcases Nat.even_or_odd' r with ⟨t,ht|ht⟩
  · have hi : n = d*(4*t)+d := by rw [he,ht]; ring
    have h4 : d*(4*t)%4=0 := by rw [show d*(4*t)=4*(d*t) by ring]; omega
    obtain ⟨p,hp,h3,hn⟩ := has_neg_scale (d*(4*t)) (by omega) h4
    let _ : Fact p.Prime := ⟨hp⟩
    have hnz := L_block (d := d) h3 hn
    exfalso
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (x : ZMod p)) hnz _ h3
    rw [← Nat.cast_pow, ← hx, Nat.cast_mul, hi, Scale.shiftL hn d]
    ring
  · refine ⟨?_,⟨t,ht⟩⟩
    rcases Nat.even_or_odd d with hd|hd
    · have hi : n+d = d*(4*(t+1)) := by rw [he,ht]; ring
      have h4 : (n+d)%4=0 := by rw [hi, show d*(4*(t+1))=4*(d*(t+1)) by ring]; omega
      obtain ⟨p,hp,h3,hn⟩ := has_neg_scale (n+d) (by omega) h4
      let _ : Fact p.Prime := ⟨hp⟩
      have hnz := L_block (d := d) (r := t+1) h3 (hi ▸ hn)
      exfalso
      apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (x : ZMod p)) hnz _ h3
      rw [← Nat.cast_pow, ← hx, Nat.cast_mul, (Scale.back hn).2, hd.neg_one_pow]
      ring
    · exact hd

lemma Lzero_exclude {n x : ℕ} (hn : 0 < n) (h4 : n%4=0)
    (hx : lucas n * 2 = x^2) : False := by
  obtain ⟨p,hp,h3,hs⟩ := has_neg_scale n hn h4
  let _ : Fact p.Prime := ⟨hp⟩
  have hv := Scale.shiftL hs 0
  rw [Nat.add_zero, lucas, Nat.cast_ofNat] at hv
  have hnz : (2:ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp he
    have := Nat.le_of_dvd (by decide) hd
    omega
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (x : ZMod p)) hnz _ h3
  rw [← Nat.cast_pow, ← hx, Nat.cast_mul, Nat.cast_ofNat, hv]
  ring

end Sun

end

/-! ## 9. Coprime factors and square quotients -/

section
namespace Sun

lemma coprime_power {u v z q : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) (hp : u * v = z^q) : ∃ x : ℕ, u = x^q := by
  refine ⟨∏ p ∈ u.primeFactors, p ^ z.factorization p, ?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hu.ne').trans ?_
  apply Finset.prod_congr rfl
  intro p h
  have hnot : ¬ p ∣ v := fun h' =>
    (Nat.prime_of_mem_primeFactors h).ne_one
      ((hc.of_dvd_left (Nat.dvd_of_mem_primeFactors h)).eq_one_of_dvd h')
  have he := congrArg (fun t : ℕ => t.factorization p) hp
  rw [Nat.factorization_mul hu.ne' hv.ne', Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id, Nat.factorization_eq_zero_of_not_dvd hnot, add_zero] at he
  rw [he, ← pow_mul, Nat.mul_comm q]

lemma unscale_square {g u v z : ℕ} (hg : 0 < g)
    (h : (g*u) * (g*v) = z^2) : ∃ x : ℕ, u*v=x^2 := by
  have he : g^2 * (u*v) = z^2 := by rw [← h]; ring
  have hd : g ∣ z := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    ⟨u*v, he.symm⟩
  obtain ⟨x,rfl⟩ := hd
  rw [mul_pow] at he
  exact ⟨x,Nat.eq_of_mul_eq_mul_left (by positivity) he⟩

lemma square_factor {a b z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a*b=z^2) : ∃ x : ℕ, a = Nat.gcd a b * x^2 := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ha' : g * (a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : g * (b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  obtain ⟨t,ht⟩ := unscale_square (u := a/g) (v := b/g) (z := z) hg (by rw [ha',hb',h])
  have hp : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have hq : 0 < b/g := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  obtain ⟨x,hx⟩ := coprime_power hp hq (Nat.coprime_div_gcd_div_gcd hg) ht
  exact ⟨x,ha'.symm.trans (congrArg (g * ·) hx)⟩

lemma square_down {a b g z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hg : Nat.gcd a b = g) (h : a*b=z^2) : ∃ x : ℕ, a*g=x^2 := by
  obtain ⟨x,hx⟩ := square_factor ha hb h
  rw [hg] at hx
  exact ⟨g*x,by rw [hx]; ring⟩

lemma pow_between {x a b : ℕ} (ha : a^2 < x) (hb : x < (a+1)^2) (hx : x=b^2) :
    False := by
  rw [hx] at ha hb
  have := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp ha
  have := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp hb
  omega

end Sun

end

/-! ## 10. Reduction of the Lucas gcd by subtraction -/

section
/- The subtraction step for Lucas indices preserves the gcd. -/
namespace Sun

lemma OMul.le {d n : ℕ} (h : (∃ r : ℕ, n = d * (2*r+1))) : d ≤ n := by
  obtain ⟨t,rfl⟩ := h
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma OMul.add_two {d m k : ℕ} (hm : (∃ r : ℕ, m = d * (2*r+1))) (hk : (∃ r : ℕ, k = d * (2*r+1))) :
    (∃ r : ℕ, (k+2*m) = d * (2*r+1)) := by
  obtain ⟨r,rfl⟩ := hm
  obtain ⟨t,rfl⟩ := hk
  exact ⟨t+2*r+1,by ring⟩

lemma OMul.sub_two {d m k n : ℕ} (hm : (∃ r : ℕ, m = d * (2*r+1))) (hk : (∃ r : ℕ, k = d * (2*r+1)))
    (hd : 0 < d) (he : n+k=2*m) : (∃ r : ℕ, n = d * (2*r+1)) := by
  obtain ⟨r,rfl⟩ := hm
  obtain ⟨t,rfl⟩ := hk
  rw [show 2*(d*(2*r+1)) = d*(4*r+2) by ring] at he
  have hi : 2*t+1 ≤ 4*r+2 := Nat.le_of_mul_le_mul_left
    (show d*(2*t+1) ≤ d*(4*r+2) by omega) hd
  refine ⟨2*r-t,?_⟩
  suffices n + d*(2*t+1) = d*(2*(2*r-t)+1) + d*(2*t+1) from Nat.add_right_cancel this
  rw [he, ← Nat.mul_add, show 2*(2*r-t)+1+(2*t+1)=4*r+2 by omega]

lemma Spec.symm {m n : ℕ} (h : (Nat.gcd (lucas m) (lucas n) ∣ 2 ∨
    ∃ d : ℕ, 0 < d ∧ Nat.gcd (lucas m) (lucas n) = lucas d ∧ (∃ r : ℕ, m = d * (2*r+1)) ∧ (∃ r : ℕ, n = d * (2*r+1)))) : (Nat.gcd (lucas n) (lucas m) ∣ 2 ∨
    ∃ d : ℕ, 0 < d ∧ Nat.gcd (lucas n) (lucas m) = lucas d ∧ (∃ r : ℕ, n = d * (2*r+1)) ∧ (∃ r : ℕ, m = d * (2*r+1))) := by
  rw [Nat.gcd_comm]
  rcases h with h|⟨d,hd,hh,hm,hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨d,hd,hh,hn,hm⟩

lemma gcd_step {m n k t u : ℕ}
    (he : ∀ v : ℕ, (lucas n : ZMod v) + (-1)^t * (lucas k : ZMod v) = (lucas m : ZMod v) * lucas u) :
    Nat.gcd (lucas m) (lucas n) = Nat.gcd (lucas m) (lucas k) := by
  have hd (v : ℕ) (h : v ∣ lucas m) : v ∣ lucas n ↔ v ∣ lucas k := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    have hv := he v
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul] at hv
    rcases Nat.even_or_odd t with ht|ht
    · rw [ht.neg_one_pow, one_mul] at hv
      constructor <;> intro h0 <;> simpa [h0] using hv
    · rw [ht.neg_one_pow, neg_one_mul] at hv
      constructor <;> intro h0 <;> simpa [h0] using hv
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((hd _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((hd _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)))

theorem Lgcd (m n : ℕ) (hmn : m ≤ n) : (Nat.gcd (lucas m) (lucas n) ∣ 2 ∨
    ∃ d : ℕ, 0 < d ∧ Nat.gcd (lucas m) (lucas n) = lucas d ∧ (∃ r : ℕ, m = d * (2*r+1)) ∧ (∃ r : ℕ, n = d * (2*r+1))) := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases hm : m = 0
    · exact Or.inl (hm.symm ▸ (show Nat.gcd (lucas 0) (lucas n) ∣ 2 from Nat.gcd_dvd_left _ _))
    by_cases he : m = n
    · subst n
      exact Or.inr ⟨m,by omega,Nat.gcd_self _,⟨0,by ring⟩,⟨0,by ring⟩⟩
    have recur (k : ℕ) (hkn : k < n) : (Nat.gcd (lucas m) (lucas k) ∣ 2 ∨
    ∃ d : ℕ, 0 < d ∧ Nat.gcd (lucas m) (lucas k) = lucas d ∧ (∃ r : ℕ, m = d * (2*r+1)) ∧ (∃ r : ℕ, k = d * (2*r+1))) := by
      rcases Nat.le_total m k with h|h
      · exact ih k hkn m h
      · exact Spec.symm (ih m (by omega) k h)
    by_cases h : 2*m ≤ n
    · let k := n-2*m
      have eq : n = k+2*m := by dsimp [k]; omega
      have hg : Nat.gcd (lucas m) (lucas n) = Nat.gcd (lucas m) (lucas k) := by
        apply gcd_step (t := m) (u := k+m)
        intro v
        rw [eq, mul_comm (lucas m : ZMod v)]
        exact Lproduct k m
      rw [hg]
      rcases recur k (by omega) with h|⟨d,hd,hh,hm,hk⟩
      · exact Or.inl h
      · exact Or.inr ⟨d,hd,hh,hm,eq.symm ▸ OMul.add_two hm hk⟩
    · let k := 2*m-n
      let t := n-m
      have eq : n+k=2*m := by dsimp [k]; omega
      have eq1 : n=k+2*t := by dsimp [t]; omega
      have eq2 : m=k+t := by dsimp [t]; omega
      have hg : Nat.gcd (lucas m) (lucas n) = Nat.gcd (lucas m) (lucas k) := by
        apply gcd_step (t := t) (u := t)
        intro v
        have hv := Lproduct (R := ZMod v) k t
        rwa [← eq1, ← eq2] at hv
      rw [hg]
      rcases recur k (by omega) with h|⟨d,hd,hh,hm,hk⟩
      · exact Or.inl h
      · exact Or.inr ⟨d,hd,hh,hm,OMul.sub_two hm hk hd eq⟩

end Sun

end

/-! ## 11. Square products of Lucas numbers -/

section
namespace Sun

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Ldiv_odd {n d : ℕ} (h : (∃ r : ℕ, n = d * (2*r+1))) : lucas d ∣ lucas n := by
  obtain ⟨r,rfl⟩ := h
  have he := scale_of_L (p := lucas d) ((ZMod.natCast_eq_zero_iff (lucas d) (lucas d)).mpr (dvd_refl _))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [show d*(2*r+1)=2*d*r+d by ring, Scale.shiftL (Scale.mul he r) d,
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _), mul_zero]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lthree_not {n : ℕ} (h : Odd n) : ¬ 3 ∣ lucas n := by
  intro hd
  have e := Nat.mod_eq_zero_of_dvd hd
  rw [Lmod3] at e
  rw [Nat.odd_iff] at h
  have : n%8 = 1 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 7 := by omega
  rcases this with h0|h0|h0|h0 <;> rw [h0] at e <;> norm_num [lucas] at e

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Ltriple_odd {n : ℕ} (h : Odd n) : lucas (3*n) = lucas n * (lucas n^2+3) := by
  have he := Ltriple (R := ℤ) n
  rw [h.neg_one_pow, mul_neg_one, sub_neg_eq_add] at he
  exact_mod_cast he

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lcoprime {n : ℕ} (hn : Odd n) : Nat.Coprime (lucas n^2+3) (lucas n) := by
  rw [sq, Nat.coprime_mul_left_add_left, Nat.coprime_comm]
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr (Lthree_not hn)).symm

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lodd_table : ∀ i j : Fin 24,
    i.val % 2 = 1 → j.val % 2 = 1 → i.val % 4 ≠ j.val % 4 →
    ∀ t : Fin 16, lucas i.val % 16 = (lucas j.val % 16 * (t.val ^ 2 % 16)) % 16 →
    i.val % 3 = 0 ∧ j.val % 3 ≠ 0 := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lodd_mixed {n d x : ℕ} (hn : Odd n) (hd : Odd d) (h4 : n%4 ≠ d%4)
    (hx : lucas n = lucas d * x^2) : 3 ∣ n ∧ ¬3 ∣ d := by
  have h1 := Nat.odd_iff.mp hn
  have h2 := Nat.odd_iff.mp hd
  have he := congrArg (· % 16) hx
  change lucas n % 16 = (lucas d * x^2) % 16 at he
  rw [Nat.mul_mod, Nat.pow_mod, Lmod16 n, Lmod16 d] at he
  have hv := Lodd_table ⟨n%24,by omega⟩ ⟨d%24,by omega⟩ (by simp; omega) (by simp; omega)
    (by simp; omega) ⟨x%16,by omega⟩ he
  change n%24%3 = 0 ∧ d%24%3 ≠ 0 at hv
  omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lodd_class {n d r x : ℕ} (hn : 3 < n) (hd : d < n)
    (he : n = d*(2*r+1)) (hx : lucas n = lucas d * x^2) : False := by
  have hp : lucas n * lucas d = (lucas d*x)^2 := by rw [hx]; ring
  obtain ⟨hd',hr⟩ := Lodd_exclude hd he hp
  have hn' : Odd n := he.symm ▸ hd'.mul (show Odd (2*r+1) from ⟨r,rfl⟩)
  have h4 : n%4 ≠ d%4 := by
    have hr' : (2*r+1)%4=3 := by rw [Nat.odd_iff] at hr; omega
    rw [he, Nat.mul_mod, hr']
    rw [Nat.odd_iff] at hd'
    omega
  obtain ⟨hn3,hd3⟩ := Lodd_mixed hn' hd' h4 hx
  rw [he] at hn3
  obtain ⟨v,hv⟩ := (Nat.prime_three.dvd_mul.mp hn3).resolve_left hd3
  have hvo : Odd v := by rw [Nat.odd_iff]; omega
  let u := d*v
  have hu : Odd u := hd'.mul hvo
  have he' : n = 3*u := by rw [he,hv]; dsimp [u]; ring
  have hld : lucas d ∣ lucas u := by
    obtain ⟨t,ht⟩ := hvo
    exact Ldiv_odd ⟨t,by dsimp [u]; rw [ht]⟩
  have hc := Lcoprime hu
  have hcp := hc.mul_right (hc.of_dvd_right hld)
  rw [he', Ltriple_odd hu] at hp
  have hh : (lucas u^2+3)*(lucas u*lucas d) = (lucas d*x)^2 := by rw [← hp]; ring
  obtain ⟨y,hy⟩ := coprime_power (by omega) (Nat.mul_pos (Lpos u) (Lpos d)) hcp hh
  have hg := Lgt u (by omega)
  exact pow_between (a := lucas u) (by omega) (by nlinarith) hy

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lsquare_class {n x : ℕ} (hn : 3 < n) (hx : lucas n = x^2) : False := by
  rcases Nat.even_or_odd' n with ⟨r,hr|hr⟩
  · have he := Ldouble (R := ℤ) r
    rw [← hr, hx] at he
    have hgt := Lgt r (by omega)
    have ht : (3:ℤ) ≤ lucas r := by exact_mod_cast hgt
    push_cast at he
    rcases Nat.even_or_odd r with h|h
    · rw [h.neg_one_pow] at he
      by_cases hj : (x:ℤ) < lucas r
      · have hl : (x:ℤ) ≤ lucas r - 1 := by omega
        nlinarith [Nat.cast_nonneg (α := ℤ) x]
      · nlinarith
    · rw [h.neg_one_pow] at he
      by_cases hj : (lucas r:ℤ) < x
      · have hl : (lucas r:ℤ) + 1 ≤ x := by omega
        nlinarith
      · nlinarith [Nat.cast_nonneg (α := ℤ) x]
  · exact Lodd_class (d := 1) (r := r) (x := x) hn (by omega) (by omega)
      (by rw [lucas,one_mul];exact hx)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Ltwice_class {n x : ℕ} (hn : 6 < n) (hx : lucas n = 2*x^2) : False := by
  have ht : n%12 = 6 ∨ n%12 = 0 := by
    have he : lucas n % 8 = 2 * ((x%8)^2 % 8) % 8 := by
      rw [hx, Nat.mul_mod, Nat.pow_mod]
    rw [Lmod8] at he
    have hh : ∀ t : Fin 12, ∀ z : Fin 8, lucas t.val % 8 = 2 * (z.val^2 % 8) % 8 →
        t.val = 6 ∨ t.val = 0 := by decide +kernel
    exact hh ⟨n%12,by omega⟩ ⟨x%8,by omega⟩ he
  rcases ht with h|h
  · have hs : lucas n * lucas 6 = (6*x)^2 := by rw [hx,show lucas 6 = 18 by rfl]; ring
    have he : n = 6*(2*(n/12)+1) := by omega
    have ho := (Lodd_exclude hn he hs).1
    exact (by decide : ¬ Odd (6:ℕ)) ho
  · exact Lzero_exclude (x := 2*x) (by omega : 0 < n) (by omega) (by rw [hx]; ring)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lsmall_gcd {n a x : ℕ} (hn : 6 < n) (ha : 0 < a) (hd : Nat.gcd (lucas n) a ∣ 2)
    (hx : lucas n * a = x^2) : False := by
  obtain ⟨y,hy⟩ := square_factor (Lpos n) ha hx
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
  · rw [h,one_mul] at hy
    exact Lsquare_class (by omega) hy
  · rw [h] at hy
    exact Ltwice_class hn hy

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem no_lucas_square {m n x : ℕ} (hmn : m < n) (hn : 6 < n)
    (hx : lucas m * lucas n = x^2) : False := by
  rw [Nat.mul_comm] at hx
  rcases Spec.symm (Lgcd m n hmn.le) with h|⟨d,hd,hg,⟨r,hr⟩,hm⟩
  · exact Lsmall_gcd hn (Lpos m) h hx
  · obtain ⟨y,hy⟩ := square_factor (Lpos n) (Lpos m) hx
    rw [hg] at hy
    exact Lodd_class (by omega) (lt_of_le_of_lt (OMul.le hm) hmn) hr hy

end Sun

end

/-! ## 12. Square products of Fibonacci numbers -/

section
namespace Sun
open Nat (fib)

lemma Feven_class {d t y : ℕ} (hd : 0 < d) (ht : 6 < t) (hdt : d ∣ t)
    (h : fib (2*t) = fib d * y^2) : False := by
  obtain ⟨v,hv⟩ := Nat.isDvdSequence_fib d t hdt
  have hvp : 0 < v := by
    have htp := Nat.fib_pos.mpr (by omega : 0 < t)
    by_contra! h0
    rw [hv,show v=0 by omega,mul_zero] at htp
    omega
  rw [fib_twice, hv, Nat.mul_assoc] at h
  have he := Nat.eq_of_mul_eq_mul_left (Nat.fib_pos.mpr hd) h
  rw [mul_comm] at he
  have gg : Nat.gcd (lucas t) v ∣ 2 := by
    apply dvd_trans _ (FgcdL t)
    rw [hv]
    exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left v _)) (Nat.gcd_dvd_left _ _)
  exact Lsmall_gcd ht hvp gg he

theorem no_fib_square {m n x : ℕ} (hm : 0 < m) (hmn : m < n) (hn : 12 < n)
    (hx : fib m * fib n = x^2) : False := by
  rw [mul_comm] at hx
  obtain ⟨y,hy⟩ := square_factor (Nat.fib_pos.mpr (hm.trans hmn)) (Nat.fib_pos.mpr hm) hx
  rw [← Nat.fib_gcd] at hy
  let d := Nat.gcd n m
  have hd : 0 < d := Nat.gcd_pos_of_pos_right n hm
  have hdn : d < n := lt_of_le_of_lt (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hmn
  obtain ⟨k,hk⟩ : d ∣ n := Nat.gcd_dvd_left _ _
  change fib n = fib d * y^2 at hy
  rcases Nat.even_or_odd' k with ⟨t,ht|ht⟩
  · have he : n = 2*(d*t) := by rw [hk,ht]; ring
    rw [he] at hy
    exact Feven_class hd (by omega) (dvd_mul_right d t) hy
  · have he : n = d*(2*t+1) := by rw [hk,ht]
    exact Fodd_exclude hdn he (x := fib d * y) (by rw [hy]; ring)

end Sun

end

/-! ## Valuations at a prime shared by two terms

For p dividing F_n the fib addition law gives
  F_(kn) = F_n c_k,  c_k F_(n+1) ≡ k F_(n+1)^k mod p.
An odd prime dividing L_n cannot divide F_n, so we apply this twice
at indices 2m and 2n. No p-adic extension field is needed here. -/
namespace Sun
open Nat (fib)

lemma fib_cofactor {n p : ℕ} (hn : 0 < n) (hp : p ∣ fib n) (k : ℕ) :
    ∃ c : ℕ, fib (n*k) = fib n * c ∧
      (c : ZMod p) * fib (n+1) = k * (fib (n+1) : ZMod p)^k ∧
      (fib (n*k+1) : ZMod p) = (fib (n+1) : ZMod p)^k := by
  have hp0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨c,hc,he,hu⟩ := ih
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have ht : (fib s : ZMod p) = fib (s.succ+1) := by
      rw [show s.succ+1 = s+2 from rfl,Nat.fib_add_two,Nat.cast_add,hp0,add_zero]
    refine ⟨c * fib s + fib (s.succ*k+1), ?_,?_,?_⟩
    · rw [Nat.mul_succ, Nat.add_succ, Nat.fib_add, hc]
      ring
    · push_cast
      rw [ht,hu,pow_succ]
      linear_combination (fib (s.succ+1) : ZMod p) * he
    · rw [Nat.mul_succ, Nat.fib_add]
      push_cast
      rw [hp0,hu,pow_succ]
      ring

lemma fib_val_mul {n k p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hd : p ∣ fib n) (hk : ¬ p ∣ k) :
    padicValNat p (fib (n*k)) = padicValNat p (fib n) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc,he,_⟩ := fib_cofactor hn hd k
  have ha : (fib (n+1) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have h' := Nat.dvd_gcd hd h
    rw [(Nat.fib_coprime_fib_succ n).gcd_eq_one] at h'
    exact hp.not_dvd_one h'
  have hk' : (k : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hpc : ¬p ∣ c := by
    intro h
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul] at he
    exact (mul_ne_zero hk' (pow_ne_zero k ha)) he.symm
  have hc0 : c ≠ 0 := fun h => hpc (h.symm ▸ dvd_zero _)
  rw [hc,padicValNat.mul (Nat.fib_pos.mpr hn).ne' hc0,
      padicValNat.eq_zero_of_not_dvd hpc,Nat.add_zero]

lemma joint_fib {m n p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : p.Prime)
    (hpm : ¬ p ∣ m) (hpn : ¬ p ∣ n) (hM : p ∣ fib m) (hN : p ∣ fib n) :
    padicValNat p (fib m) = padicValNat p (fib n) := by
  rw [← fib_val_mul hm hp hM hpn, ← fib_val_mul hn hp hN hpm, Nat.mul_comm m n]

lemma val_double {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (h2 : ¬p ∣ 2) (h : p ∣ lucas n) :
    padicValNat p (fib (2*n)) = padicValNat p (lucas n) := by
  have : Fact p.Prime := ⟨hp⟩
  have h' : ¬p ∣ fib n := fun a => h2 (dvd_trans (Nat.dvd_gcd a h) (FgcdL n))
  rw [fib_twice,padicValNat.mul (Nat.fib_pos.mpr hn).ne' (Lpos n).ne',
      padicValNat.eq_zero_of_not_dvd h',Nat.zero_add]

lemma joint_lucas {m n p : ℕ} (hn : 0 < n) (hp : p.Prime) (h2 : ¬p ∣ 2)
    (hpm : ¬ p ∣ max m 1) (hpn : ¬ p ∣ n) (hM : p ∣ lucas m) (hN : p ∣ lucas n) :
    padicValNat p (lucas m) = padicValNat p (lucas n) := by
  have hm : 0 < m := by
    by_contra! h
    rw [show m=0 by omega] at hM
    exact h2 hM
  rw [Nat.max_eq_left hm] at hpm
  rw [← val_double hm hp h2 hM, ← val_double hn hp h2 hN]
  apply joint_fib (by omega) (by omega) hp
  · exact fun h => (hp.dvd_mul.mp h).elim h2 hpm
  · exact fun h => (hp.dvd_mul.mp h).elim h2 hpn
  · rw [fib_twice]
    exact dvd_mul_of_dvd_right hM _
  · rw [fib_twice]
    exact dvd_mul_of_dvd_right hN _

lemma no_odd_power {x y b q p : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hp : p.Prime)
    (h1 : 0 < padicValNat p y) (h2 : padicValNat p y ≤ 2)
    (hj : p ∣ x → padicValNat p x = padicValNat p y)
    (he : x*y=b^q) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have h : q ∣ padicValNat p x + padicValNat p y := by
    rw [← padicValNat.mul hx.ne' hy.ne', he,padicValNat.pow]
    exact dvd_mul_right _ _
  have hd : q ∣ padicValNat p y := by
    by_cases hpx : p ∣ x
    · rw [hj hpx, ← two_mul] at h
      exact (hq.dvd_mul.mp h).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    · rwa [padicValNat.eq_zero_of_not_dvd hpx, zero_add] at h
  have := Nat.le_of_dvd h1 hd
  omega
end Sun

/-- For each individual term past the cutoff, the primes at least 7
with multiplicity one or two cannot all divide any positive t ≤ n². -/
def H1 : Prop :=
  ∀ n : ℕ, 1100 ≤ n → ∀ x : ℕ, x = Nat.fib n ∨ x = lucas n →
    ∀ t : ℕ, 0 < t → t ≤ n^2 →
      ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ ¬ p ∣ t ∧
        0 < padicValNat p x ∧ padicValNat p x ≤ 2

/-- The bounded calculation, stated for prime exponents. -/
def H2 : Prop :=
  (∀ m n b q : ℕ, 2 < m → m < n → n ≤ 1100 → q.Prime →
    Nat.fib m * Nat.fib n = b^q → Nat.fib m * Nat.fib n = 2^4) ∧
  (∀ m n b q : ℕ, m < n → n ≤ 1100 → q.Prime →
    lucas m * lucas n = b^q →
    lucas m * lucas n = 2^3 ∨ lucas m * lucas n = 6^2 ∨ lucas m * lucas n = 2^2)

open Sun

lemma witness {m n x : ℕ} (h : H1) (hmn : m < n) (hn : 1100 ≤ n)
    (hx : x = fib n ∨ x = lucas n) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ 2 ∧ ¬p ∣ max m 1 ∧ ¬p ∣ n ∧
      0 < padicValNat p x ∧ padicValNat p x ≤ 2 := by
  obtain ⟨p,hp,h7,ht,ha,hb⟩ := h n hn x hx (max m 1 * n)
    (Nat.mul_pos (by omega) (by omega)) (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  refine ⟨p,hp,Nat.not_dvd_of_pos_of_lt (by decide) (by omega),?_,?_,ha,hb⟩
  · exact fun hd => ht (dvd_mul_of_dvd_left hd _)
  · exact fun hd => ht (dvd_mul_of_dvd_right hd _)

lemma classify_fib (h1 : H1) (h2 : H2) {m n b q : ℕ} (hm : 2 < m) (hmn : m < n)
    (hq : q.Prime) (he : fib m * fib n = b^q) : fib m * fib n = 2^4 := by
  by_cases hn : n ≤ 1100
  · exact h2.1 _ _ _ _ hm hmn hn hq he
  exfalso
  by_cases h : q=2
  · subst q
    exact no_fib_square (by omega) hmn (by omega) he
  obtain ⟨p,hp,_,hpm,hpn,ha,hb⟩ := witness h1 hmn (by omega) (Or.inl rfl)
  rw [Nat.max_eq_left (by omega : 1 ≤ m)] at hpm
  have hd : p ∣ fib n := by
    by_contra hnd
    rw [padicValNat.eq_zero_of_not_dvd hnd] at ha
    omega
  exact no_odd_power (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega)) hq
    (by have := hq.two_le; omega) hp ha hb
    (fun hm' => joint_fib (by omega) (by omega) hp hpm hpn hm' hd) he

lemma classify_lucas (h1 : H1) (h2 : H2) {m n b q : ℕ} (hmn : m < n)
    (hq : q.Prime) (he : lucas m * lucas n = b^q) :
    lucas m * lucas n = 2^3 ∨ lucas m * lucas n = 6^2 ∨ lucas m * lucas n = 2^2 := by
  by_cases hn : n ≤ 1100
  · exact h2.2 _ _ _ _ hmn hn hq he
  exfalso
  by_cases h : q=2
  · subst q
    exact no_lucas_square hmn (by omega) he
  obtain ⟨p,hp,hp2,hpm,hpn,ha,hb⟩ := witness h1 hmn (by omega) (Or.inr rfl)
  have hd : p ∣ lucas n := by
    by_contra hnd
    rw [padicValNat.eq_zero_of_not_dvd hnd] at ha
    omega
  exact no_odd_power (Lpos m) (Lpos n) hq (by have := hq.two_le; omega) hp ha hb
    (fun hm' => joint_lucas (by omega) hp hp2 hpm hpn hm' hd) he

lemma prime_exponent {x : ℕ} (hx : IsPerfectPower x) :
    ∃ b q : ℕ, q.Prime ∧ x=b^q := by
  obtain ⟨k,e,_,he,hk⟩ := hx
  obtain ⟨q,hq,t,ht⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  exact ⟨k^t,q,hq,by rw [hk,ht,Nat.mul_comm q t,pow_mul]⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_485037.main := by
  intro h1 h2
  constructor
  · ext x
    constructor
    · rintro ⟨hx,m,n,hm,hmn,rfl⟩
      obtain ⟨b,q,hq,h⟩ := prime_exponent hx
      exact classify_fib h1 h2 hm hmn hq h
    · intro hx
      change x = 2^4 at hx
      subst x
      exact ⟨⟨2,4,by decide,by decide,rfl⟩,3,6,by decide,by decide,by decide⟩
  · ext x
    constructor
    · rintro ⟨hx,m,n,hmn,rfl⟩
      obtain ⟨b,q,hq,h⟩ := prime_exponent hx
      exact classify_lucas h1 h2 hmn hq h
    · intro hx
      change x = 2^3 ∨ x = 6^2 ∨ x = 2^2 at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨⟨2,3,by decide,by decide,rfl⟩,0,3,by decide,by decide⟩
      · exact ⟨⟨6,2,by decide,by decide,rfl⟩,0,6,by decide,by decide⟩
      · exact ⟨⟨2,2,by decide,by decide,rfl⟩,1,3,by decide,by decide⟩

end OMA.R_mo_485037_R2
